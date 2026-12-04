# Mathematical conventions

The Euclidean model uses the negative quadratic form

```math
Q(x)=-\sum_i x_i^2,
```

so the standard Clifford generators satisfy

```math
e_i^2=-1,
\qquad
e_i e_j+e_j e_i=0\quad(i\neq j).
```

The Dirac operator is taken with left Clifford multiplication,

```math
D=\sum_i e_i\partial_i,
```

and the polynomial position operator is

```math
X=\sum_i e_i x_i.
```

The Euler operator is

```math
E=\sum_i x_i\partial_i.
```

For operators, the commutator convention is

```math
[A,B]=AB-BA.
```

With these conventions, the polynomial API exposes

```math
D^2=-\Delta,
\qquad
X^2=-|x|^2,
\qquad
DX+XD=-2E-n,
```

and

```math
[E,X]=X,
\qquad
[E,D]=-D.
```

Equivalently, on a polynomial `f`,

```math
D(Xf)+X(Df)=-2E(f)-nf.
```

For a homogeneous polynomial of degree `k`, this becomes

```math
D(Xf)+X(Df)=-(2k+n)f.
```

These sign, commutator-order, and left/right-action conventions are kept explicit because several classical Clifford-analysis identities depend on them.

## Polynomial model

A Clifford-valued polynomial in `n` commuting real variables is represented as

```text
CliffordAlgebra (euclideanQuadraticForm n) ⊗[ℝ] MvPolynomial (Fin n) ℝ
```

The polynomial variables therefore remain ordinary commuting scalar variables, while Clifford coefficients live in the first tensor factor. Coordinate differentiation is induced from `MvPolynomial.pderiv` on the second factor.

For each degree `k`, the scalar homogeneous submodule from mathlib is tensored with the Euclidean Clifford algebra and mapped into the full Clifford-polynomial space. This gives the graded pieces used for Dirac degree-lowering, harmonicity, monogenicity, Fischer decomposition, monogenic projection, and fixed-degree CK bases.

## Cauchy–Kovalevskaya and Fueter conventions

`CKPolynomial n` has one time variable `x₀` and `n` spatial variables. Its coefficients lie in
`Cl_{0,n}`. The CK operator is `∂₀ + D`, where `D` acts in the spatial variables. The
[verification guide](verification.md#theorem-and-reference-review) explains the identification
with the Dirac equation for `Cl_{0,n+1}`-valued functions.

For an exponent vector `α`, the library's symmetrized Fueter polynomial extends `xᵅ`. It averages
the ordered products over all `|α|!` permutations of the factor positions. The divided-power
convention in [BDS82] extends `xᵅ/α!`, where `α! = ∏ᵢ αᵢ!`. See the
[Fueter polynomial formulas](results/ck-and-fueter.md#the-classical-symmetrized-fueter-polynomial).

## Euclidean norm and surface measure

The notation `|x|` means `√(∑ᵢ xᵢ²)`. The coordinate type `Fin n → ℝ` carries the supremum
norm in Lean. The round sphere and ball use the Euclidean norm, via the identification with
`EuclideanSpace ℝ (Fin n)`. In sphere integrals, `σ` is surface measure with total mass
`2π^{n/2}/Γ(n/2)` for `n ≥ 1`. Formulas for spherical averages include the reciprocal of this
mass. See [Polar integration and the surface measure](results/spherical-analysis.md#polar-integration-and-the-surface-measure).
