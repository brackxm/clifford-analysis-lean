/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import ClassicalAnalysis

/-!
# Deprecated names of the Clifford-free layer

The Clifford-free declarations of `CliffordAnalysis` moved to the library `ClassicalAnalysis`
(decision D26) keep their old `CliffordAnalysis` names here as deprecated aliases of the
`ClassicalAnalysis` declarations, for one release. The aliases of the moves of 2026-12-02 and
2026-12-04, released in 0.4.0, were removed for 0.5.0; what remains is the alias of
`continuous_scalarSphereRestrict`, moved on 2026-12-08.

Nothing in the library imports this module, only the root `CliffordAnalysis`: inside
`namespace CliffordAnalysis` a short name resolves to `CliffordAnalysis.X` before the opened
`ClassicalAnalysis.X`, so a module that saw these aliases would read the deprecated name.
-/

@[expose] public section

@[deprecated (since := "2026-12-08")] alias CliffordAnalysis.continuous_scalarSphereRestrict := ClassicalAnalysis.continuous_scalarSphereRestrict
