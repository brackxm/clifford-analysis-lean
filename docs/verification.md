# Verification and literature review

## Build and comparator checks

The repository maintains a zero-`sorry`, warning-free build on `main`, and this is enforced rather than merely intended. The library is built with `warningAsError`, so any Lean warning fails the build, and continuous integration additionally rejects any occurrence of `sorry` or `admit` in the sources, and checks that every theorem depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`; mathlib's environment linter runs on every module when the workflow is started by hand.

The headline theorems are stated with `sorry` in [Comparator/Challenge.lean](../Comparator/Challenge.lean).
The Comparator checks that [Comparator/Solution.lean](../Comparator/Solution.lean) proves the
same statements using only the axioms permitted by [comparator.json](../comparator.json). Lean's
kernel checks the proofs. This also covers the source statements in
[CliffordAnalysis/Literature/](../CliffordAnalysis/Literature/). For example, the file for [Bra76a]
states Theorems 2.1, 2.2, 4.1, and 5.1, Corollary 2.2, and §3 (ii)–(iii) for `f : ℝ⁴ → ℍ`.
[Its Comparator challenge](../Comparator/Challenge/Brackx1976KMonogenic.lean) restates those results.

For a local run on Linux, install `bubblewrap`, make sure `bwrap` is on `PATH`, and ensure your
system allows the sandbox to create unprivileged user namespaces. Run the following from the
project root. See the [Lake documentation](https://lean-lang.org/doc/reference/latest/Build-Tools-and-Distribution/Lake/)
for the sandbox requirements.

```bash
lake comparator
```

The full configuration is judged in batches. `comparator.json` names 12,308 theorems. The sandboxed
exporter receives one command-line argument per name, plus about 90 fixed ones, and bubblewrap
accepts at most 9,000. A batch is a copy of `comparator.json` whose list of theorem names keeps a slice of
the names, judged by its own `lake comparator --config <batch file>` run; `comparator.json` itself
is never modified. For example, batches of 500:

```bash
mkdir -p .lake/batches
python3 -c '
import json
c = json.load(open("comparator.json")); names = c["theorem_names"]
for k in range(0, len(names), 500):
    json.dump(dict(c, theorem_names=names[k:k + 500]), open(f".lake/batches/{k // 500:03}.json", "w"))'
for b in .lake/batches/*.json; do lake comparator --config "$b" || echo "REJECTED $b"; done
```

All batches must be accepted. [scripts/comparator_batched.py](../scripts/comparator_batched.py) does the
same with a memory watchdog and writes a summary of the verdicts to
`.lake/comparator-batched/summary.txt` (`python3 -B scripts/comparator_batched.py --batch-size 2000`).
Measured on 7 December 2026, a batch of 1,000 names peaked at 6.5 GB
of memory and took six minutes. On NixOS, lake's sandbox
hides `/run`: put the real directories of `git`, `env` and the shell utilities first on `PATH`, and
set `COMPARATOR_BWRAP` to the Nix store's `bwrap`.

## Checks you can run

The archive includes the checks behind the claims above, under [scripts/](../scripts/). Run them from the
project root after `lake build`:

| Command | What it checks |
|---|---|
| `lake build` | both libraries build; with `warningAsError`, a `sorry` fails the build |
| `python3 scripts/find_sorry.py` | no `sorry` or `admit` in the code of `CliffordAnalysis` and `ClassicalAnalysis` (comments and strings are skipped) |
| `lake env lean scripts/check_axioms.lean` | every theorem depends only on `propext`, `Classical.choice` and `Quot.sound` |
| `python3 -B scripts/check_shake.py` | no import that `lake shake` would remove |
| `python3 -B scripts/comparator_batched.py --batch-size 2000` | `lake comparator` accepts every name of `comparator.json`, in batches (sandboxed; see above) |
| `bash scripts/lint_all.sh` | mathlib's environment linter passes on every module, in chunks of eight; it takes hours and needs a lot of memory (`LINT_JOBS=n` runs `n` chunks at a time) |

## Results not yet proved

A few numbered results of the sources are not yet proved. They are stated as the source states
them, with `sorry`, in the separate library [Open/](../Open/), next to the
[Literature](../CliffordAnalysis/Literature/) file of their source. That library is outside the
default build target, nothing imports it, and `comparator.json` does not name it; when a result is
proved, it moves to the Literature file. In this version it holds the kernel system of the
Clifford–Fourier transform in odd dimension from [DBDS11]
([Open/DeBieEtAl2011CliffordFourierClass.lean](../Open/DeBieEtAl2011CliffordFourierClass.lean)).

## Project metadata

`formalization.yaml` describes the project in the [formalization.yaml](https://github.com/mathlib-initiative/formalization.yaml) v0.4 format.

## Theorem and reference review

The theorem and reference audit compares individual results with the literature, including
differences in hypotheses and identities that hold by definition. CI checks that every library
module is named in an audit document. Each finding applies to the revision recorded by its audit
part. Some helper declarations, including simp lemmas and steps internal to reviewed proofs,
have no individual audit row.

Among the ten polarization modules under
`CliffordAnalysis/IndependentProofs/Polarization/`, five prove a combinatorial cancellation which, on its own,
is not identified with the Dirac image and so is *not* a proof of monogenicity; the identification
is `CliffordAnalysis.ckDirac_ckFueterSymmetrizedSum_eq_ckFueterPairContextsSum`, and
`ckDirac_ckFueterSymmetrizedSum_of_context` derives monogenicity from the
context-swap cancellation alone — independently of
`ckDirac_ckFueterSymmetrizedSum_of_polarization` and of
`ckDirac_ckFueterSymmetrizedSum`. The independence is structural: neither module holding those
two proofs is among the imports of `IndependentProofs/Polarization/DiracExpansion.lean`, so it cannot appeal to
them. There are three independent routes. Note that the bridge lemma
`ckFueterPairContexts_concat_perm` is a permutation of context lists, and an equality of them only
for words of length at most two.

**The literature labels are pinned.** The statements checked against the literature are listed
in the [reference key](references.md#reference-key), with theorem, equation, and page numbers and the level
of each pin. The key also identifies conventional attributions. The Lean definitions and proofs
are independent formalizations.

**What Lean checks.** Lean checks derivability from the formal definitions and axioms. The
literature review compares the formal statements with their classical counterparts. The CK
coefficient and dimension conventions affect how two results should be cited.

- **`CKPolynomial n` takes values in `Cl_{0,n}`**, so "CK-monogenic" means
  `(∂₀+∑_{i=1}ⁿeᵢ∂ᵢ)f = 0` for `Cl_{0,n}`-valued `f` on
  `ℝ^{n+1}` — the sources' Cauchy–Riemann operator with `e₀` read as the identity. It
  becomes monogenicity for the Dirac operator of `ℝ^{n+1}` with values in
  `Cl_{0,n+1}` only through the `e₀` identification
  `eⱼ ↦ e_{j+1}e₀` (`CliffordAnalysis.mem_ckMonogenicSubmodule_iff_smoothMonogenicOnNhd_ckIdentification`,
  `CliffordAnalysis/CKSmooth/Identification.lean`); every `Cl_{0,n+1}`-valued monogenic
  function is `ψ(F₁)+ψ(F₂)e₀` with `(∂₀+D)F₁ = (∂₀+D)F₂ = 0`
  (`CliffordAnalysis.exists_eq_ckIdentification_add`,
  `CliffordAnalysis.smoothMonogenicOnNhd_ckIdentification_add_iff`); so
  `ψ(CK g₁)+ψ(CK g₂)e₀` is the CK extension of
  `ψ(g₁)+ψ(g₂)e₀` for the Dirac operator of `ℝ^{n+1}` [DSS92, II.0.2.4, Theorem, p. 151]
  (`CliffordAnalysis.smoothMonogenicOnNhd_ckIdentification_ckExtension`), and for `n ≥ 1` the only
  one [DSS92, II.0.2.4, Remark (2), p. 152] (`CliffordAnalysis.eqOn_ckIdentification_ckExtension`).
  On `CKPolynomial n` itself the identification is the injective map
  `a⊗q ↦ ψ(a)⊗q(y)` into the Clifford polynomials on `ℝ^{n+1}`, with
  `D_{n+1}Φ(F) = e₀Φ((∂₀+D)F)`
  (`CliffordAnalysis.polynomialDirac_ckIdentificationPolynomial`,
  `CliffordAnalysis.ckDirac_eq_zero_iff_polynomialDirac_ckIdentificationPolynomial`). The
  Fueter–Sce theorem and Sommen's generalization carry over to the Dirac operator of
  `ℝ^{n+1}` (`CliffordAnalysis.smoothMonogenicOnNhd_ckIdentification_fueterSce`,
  `CliffordAnalysis.smoothMonogenicOnNhd_ckIdentification_sommen`).
- **The CK dimension formula is boundary-data dimension transported across CK**, not the
  classical spherical-monogenic formula. The number is right for this library's conventions and
  would be misread under the conventions a reader may silently supply; with values in
  `Cl_{0,n+1}` it doubles (`CliffordAnalysis.finrank_homogeneousMonogenicSubmodule_succ`),
  and `(F,G) ↦ Φ(F)+Φ(G)e₀` is a linear isomorphism from pairs of degree-`d`
  CK-monogenic polynomials onto the degree-`d` monogenic `Cl_{0,n+1}`-valued ones
  (`CliffordAnalysis.homogeneousMonogenicCKIdentificationEquiv`).

## AI-assisted development

Initial development of *Clifford Analysis in Lean* used Anthropic's Claude Opus 5,
Claude Opus 5.5 and Claude Fable 5.1 through Claude Code, with extensive assistance in
implementation, proof search, refactoring, documentation and manuscript preparation.

The Szegő-diagonal counterexample was developed in a separate project with OpenAI's
GPT-6 Astra Pro through ChatGPT, including assistance with mathematical proof and
counterexample development, literature analysis, symbolic calculations, Lean formalization,
verification, review and manuscript preparation. GPT-6.2 assisted with further editorial
revisions, repository organization and preparation of the verification supplement.

Integration of that proof into this library used GPT-based Codex assistance for adapting
modules, resolving compatibility issues, updating documentation and running verification checks.
The update of 1 December 2026 was ported with Claude Opus 5.5 through Claude Code.

Responsibility for the mathematical claims, theorem statements, conventions, assumptions,
coefficient models and publication decisions remains with the author. Lean verifies formal
proofs relative to their definitions and axioms; it does not establish correspondence with
the intended mathematics or constitute independent mathematical review. Correspondence with
the classical sources is the subject of the theorem/reference audit. The statements checked
against those sources are pinned in the [reference key](references.md#reference-key).
The [source reading notes](references.md#source-reading-notes) give the coverage for [Sch66],
the distribution theory reference cited by [BDS82].
