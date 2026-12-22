# formal-schemes

A [Lean 4](https://leanprover.github.io/) /
[Mathlib](https://github.com/leanprover-community/mathlib4) formalization of **formal schemes**,
following Grothendieck's *Éléments de géométrie algébrique* (EGA I, Ch. 0 §7, §10 and Ch. I §10)
and the corresponding [Stacks project](https://stacks.math.columbia.edu/) chapters.

The development builds the affine theory from the ground up: adic rings and their ideals of
definition, the formal spectrum `Spf R` as a topological space, its structure sheaf `O_{Spf R}`
as an inverse limit of the structure sheaves of the infinitesimal thickenings `Spec (R ⧸ Iⁿ)`,
the computation of its sections and stalks, and the packaging of `(Spf R, O_{Spf R})` as a
locally ringed space — from which the notion of a formal scheme is defined. It then leaves the
affine case: formal schemes are glued from affine charts, completed along a closed subset of an
ambient scheme, made topologically of finite type and separated, multiplied over an adic base,
quotiented by group actions, and specialised to a formal model of the Tate curve.

## Building

This project depends on Mathlib (pinned in `lakefile.toml`). To build:

```sh
lake exe cache get   # fetch the Mathlib build cache
lake build           # build the FormalSchemes library
```

### For agents: fast local builds

`lake exe cache get` only covers Mathlib; compiling FormalSchemes itself from source is slow
and can be OOM-killed. After every successful build of `master`, CI publishes the build
outputs (`.lake/build` of this repository, plus any non-Mathlib dependency) as the public
release `lake-cache-<key>`, where the key hashes `lake-manifest.json` and `lean-toolchain`.
Instead of `lake exe cache get`, run

```sh
scripts/fetch-lake-cache.sh
```

It runs `lake exe cache get`, downloads and extracts the matching release with `curl` (no
token; needs `xz`), and then reports, via `lake build --no-build`, the modules that are not
up to date: normally only the modules changed on the current branch, which `lake build`
then rebuilds. Rerunning it is cheap. If the branch changed `lake-manifest.json` or
`lean-toolchain`, the newest release is used with a warning. See the top of the script for
options.

## Overview

Fix an *adic ring* `R` with *ideal of definition* `I` — a topological ring whose topology is the
`I`-adic topology and which is complete and Hausdorff for it (`IsAdicRing`). The **formal
spectrum** `Spf R` is the topological space `Spec (R ⧸ I)`, i.e. the closed subset of `Spec R`
cut out by `I`, equipped with the structure sheaf

```
O_{Spf R}  :=  limₙ  O_{Spec (R ⧸ I^(n+1))}
```

the inverse limit, transported to `Spf R`, of the structure sheaves of the *infinitesimal
thickenings* `Spec (R ⧸ I^(n+1))`. Following Mathlib's conventions this is treated as a sheaf of
plain commutative rings; the topological (adic) structure of EGA is recovered through the explicit
limit description of the sections.

### The affine theory

* **Global sections** recover the ring: `Γ(⊤, O_{Spf R}) ≃+* R` (EGA I, 10.1.3) —
  `FormalSpectrum.globalSectionsEquiv`.
* **Sections on a basic open** `D(f)` are the `I`-adic completion of the localization `R_f`:
  `Γ(D(f), O_{Spf R}) ≃+* AdicCompletion (I·R_f) R_f` (EGA I, 10.1.4 / Stacks Tag 0AI7) —
  `FormalSpectrum.sectionsBasicOpenEquiv`.
* **Stalks are local rings** (`FormalSpectrum.isLocalRing_structureSheaf_stalk`), so
  `(Spf R, O_{Spf R})` is a locally ringed space, `FormalSpectrum.locallyRingedSpaceObj`
  (EGA I, 10.1.6).
* **Functoriality**: a ring homomorphism `R → S` carrying `I` into `J` induces a **morphism of
  locally ringed spaces** `Spf S ⟶ Spf R` (EGA I, 10.2.2) — `FormalSpectrum.locallyRingedSpaceMap`,
  built from the underlying continuous map `FormalSpectrum.mapTop` and the comparison morphism of
  structure sheaves `FormalSpectrum.mapSheafHom`. At an adic homomorphism it is
  `IsAdicHom.spfMap`.
* **`Spf R` does not depend on the ideal of definition**: two ideals of definition of the same
  adic ring give isomorphic formal spectra (EGA I, 10.3) —
  `FormalSpectrum.generalCofinalSpfIso`.
* **Formal schemes** are defined as locally ringed spaces locally isomorphic to some `Spf R`,
  and they form a category (EGA I, 10.4.2); the affine ones are
  `AlgebraicGeometry.FormalScheme.Spf`.

### Beyond the affine case

One declaration per statement, chosen to be the entry point rather than to be complete: this list
is representative, and `FormalSchemes.lean` is the only exhaustive index of the library.

* **Gluing**: formal schemes glue from affine charts along open immersions —
  `AlgebraicGeometry.FormalScheme.GlueData`.
* **The colimit property** (EGA I, 10.6.10): a morphism `Spf R ⟶ X` into a formal scheme is
  determined by, and assembled from, its restrictions to the thickenings —
  `FormalSpectrum.existsUnique_hom_thickeningMap_formalScheme`.
* **Formal completion along a closed subset** (EGA I, 10.8): for an affine ambient scheme,
  `formalCompletion R I` is the completion of `Spec R` along `V(I)`. For a scheme presented by
  affine charts it is `AlgebraicGeometry.ChartedCompletionDatum.completionGlued`, with
  `AlgebraicGeometry.ChartedCompletionDatum.toScheme` the canonical morphism `X_{/Y} ⟶ X`.
  What makes the affine object a *completion* rather than `Spf` of a completed ring is
  `FormalSpectrum.completionStructureSheafIso`: its structure sheaf, carried along the base
  homeomorphism, is the inverse limit of the structure sheaves of the thickenings of the
  **original** ring. The glued analogue of that comparison is not proved. A scheme with an
  affine cover whose pairwise overlaps are basic opens of both charts, together with a
  `Scheme.IdealSheafData`, produces a datum —
  `AlgebraicGeometry.PrincipalAffineCover.completionDatum` — but nothing yet identifies the
  scheme glued from that datum with `X`, so its `completionGlued` is not yet `X_{/Z}` at a
  general `X`.
* **Topologically finite type** (EGA I, 10.13): the property `IsTopologicallyFiniteType`, its
  affine-local character, and the composition law
  `AlgebraicGeometry.FormalScheme.IsTopFiniteTypeHom.trans`.
* **Closed immersions and separatedness** (EGA I, 10.14–10.15):
  `AlgebraicGeometry.FormalScheme.IsClosedImmersion` and
  `AlgebraicGeometry.FormalScheme.IsSeparatedOverSpf`, the latter through the diagonal of a
  formal scheme over an affine adic base. Separatedness survives restricting the source to an
  open inside one chart, or to a union of chart ranges
  (`AlgebraicGeometry.FormalScheme.isSeparatedOverSpf_restrictOpen_of_subset_range`); at an
  arbitrary open it is open (the basic-open refinement of the chart family is in progress).
* **Fibre products** over an affine adic base, built from the completed tensor product of the
  chart algebras — `AlgebraicGeometry.BothChartedFibreDatum.generalFibreProduct`.
* **Quotients by a free, properly discontinuous action** of a discrete group, as a formal scheme —
  `AlgebraicGeometry.LocallyRingedSpace.freeActionQuotientFormalScheme`.
* **A formal model of the Tate curve**: `AlgebraicGeometry.tateCurveModel`, the two-chart circular
  quotient of the formal annulus, separated and relatively topologically of finite type over
  `Spf R` (`AlgebraicGeometry.tateCurveModel_isSeparatedOverSpf_and_isRelativelyTopFiniteType`).
  **Its period is `q²`, not `q`.** The parameter it is built from is a square root of the period:
  the object is a Néron 2-gon, and the symbol `𝔈_q` used throughout the library denotes it rather
  than the curve of period `q`. The period-`q` quotient is not reachable by the quotient
  construction above, because the one-patch shift is not properly discontinuous —
  `AlgebraicGeometry.not_isFreeProperlyDiscontinuous_tateInvPeriodAction`.
  `FormalSchemes/TateCurveModel.lean` gives two independent derivations of the period.
* **Affine Grothendieck existence** (Stacks, Lemma 30.23.1, Tag 087W), in module and algebra
  form: over a Noetherian `I`-adically complete ring `A`, finite `A`-modules are equivalent to
  compatible systems `(Mₙ)` of finite modules with `Mₙ₊₁ ⧸ I^(n+1) ≅ Mₙ` killed by `I^(n+1)` —
  `AdicSystem.fgModuleCatEquivalence` — and finite commutative `A`-algebras to compatible systems
  of finite algebras — `AdicAlgSystem.finiteAlgEquivalence`. Finite modules over such a ring are
  `I`-adically complete: `AdicSystem.isAdicComplete_of_finite`.
* **Cohomological input for global Grothendieck existence on curves** (toward EGA III 5.1.4):
  the ordered Čech complex of a two-set covering (Stacks, Definition 20.23.2, Tag 01FI) and its
  six-term exact sequence — `TwoCech.δ` — instantiated for sheaves of modules on a scheme, with
  `Γ(M, U ⊔ V) ≃ Ȟ⁰` (`AlgebraicGeometry.Scheme.Modules.cechH0Equiv`); surjectivity on affine
  sections of locally surjective maps of quasi-coherent modules (the `H¹` part of Stacks,
  Lemma 30.2.2, Tag 01XB) — `AlgebraicGeometry.surjective_app_of_isAffineOpen`; right exactness
  of `Ȟ¹` for two affines with affine intersection —
  `AlgebraicGeometry.Scheme.Modules.IsShortExactSheaf.cechMapH1_surjective`; Mittag-Leffler for
  towers of modules (Stacks, Lemma 10.86.4, Tag 0598) — `ModuleTower.limMap_surjective` — and
  the comparison of `Ȟ⁰`, `Ȟ¹` with limits along a tower — `TwoCechTower.limH0Equiv`,
  `TwoCechTower.toLimH1_bijective`; Serre's computation of `H^i(ℙ¹_A, 𝒪(d))` (Stacks,
  Lemma 30.8.1, Tag 01XT) — `ProjectiveLine.H0Equiv`, `ProjectiveLine.H1Equiv`.

## Module map: the affine core

`FormalSchemes.lean` imports the whole library — **587 modules** at commit `f2077bd`. The list
below is the twelve the library consisted of when this map was first written, and they are still
where the construction above lives and still the place to start reading; it is a sample of the
library, not an index of it.

* `FormalSchemes/AdicRing.lean` — Adic rings and ideals of definition (`IsAdicRing`);
  characterization via completeness and Hausdorffness (EGA I, Ch. 0 §7 / Stacks Tag 07E7).
* `FormalSchemes/FormalSpectrum.lean` — The topological space `Spf R = Spec (R ⧸ I)`, its closed
  embedding into `Spec R`, functoriality (`FormalSpectrum.map`), and the fact that it is a spectral
  space.
* `FormalSchemes/StructureSheaf.lean` — The thickening sheaves `thickeningSheaf I n` and the
  structure sheaf `O_{Spf R}` as the limit of their inverse system (Stacks Tag 0AI5).
* `FormalSchemes/StructureSheafSections.lean` — Level-`n` identification of the sections of the
  thickening sheaves over basic opens.
* `FormalSchemes/LocalizationQuotient.lean` — Crux lemma: localization commutes with quotient,
  `Localization.Away (mk K f) ≃+* (Localization.Away f) ⧸ K·A`.
* `FormalSchemes/AdicCompletionLimit.lean` — The adic completion as the limit of its quotient tower
  `n ↦ R ⧸ Iⁿ` (`AdicCompletion.limitRingEquiv`).
* `FormalSchemes/Sections.lean` — Sections of `O_{Spf R}`:
  `Γ(D(f), -) ≃+* AdicCompletion (I·R_f) R_f` and `Γ(⊤, -) ≃+* R` (EGA I, 10.1.3–10.1.4).
* `FormalSchemes/GermValue.lean` — Germs of structure-sheaf sections versus their values at points,
  used for the stalk analysis.
* `FormalSchemes/LimitUnits.lean` — In a limit of commutative rings, an element all of whose
  projections are units is itself a unit — the mechanism by which invertibility propagates through
  `O_{Spf R}`.
* `FormalSchemes/Spf.lean` — Stalks of `O_{Spf R}` are local rings (EGA I, 10.1.6);
  `(Spf R, O_{Spf R})` as a `SheafedSpace` / `LocallyRingedSpace`.
* `FormalSchemes/SpfMap.lean` — Functoriality of `Spf`: the continuous map `mapTop`, the induced
  morphism of structure sheaves `mapSheafHom`, and the morphism of locally ringed spaces
  `locallyRingedSpaceMap` they assemble into (EGA I, 10.2.2).
* `FormalSchemes/FormalScheme.lean` — Formal schemes as locally ringed spaces locally isomorphic to
  some `Spf R`; the affine formal scheme `FormalScheme.Spf` (EGA I, 10.4.2 / Stacks Tag 0AIL).

### The rest of the library, by theme

Representative modules only — each theme spans many more. Import `FormalSchemes` and use the
declaration names above to find the rest.

* Adic algebra: morphisms, cofinal ideals, restricted power series —
  `FormalSchemes/AdicMorphism.lean`, `FormalSchemes/CofinalAdicRing.lean`,
  `FormalSchemes/RestrictedPowerSeries.lean`
* Mapping into a formal scheme; the colimit property — `FormalSchemes/SpfHomOfFamily.lean`,
  `FormalSchemes/SpfHomFormalScheme.lean`
* Gluing, charted presentations of schemes and formal schemes — `FormalSchemes/Gluing.lean`,
  `FormalSchemes/ChartedSchemeDatum.lean`
* Formal completion of a scheme along a closed subset (EGA I, 10.8) —
  `FormalSchemes/Completion.lean`, `FormalSchemes/CompletionSheafComparison.lean`,
  `FormalSchemes/ChartedCompletionDatum.lean`,
  `FormalSchemes/ChartedCompletionToScheme.lean`, `FormalSchemes/ProjectiveLineCompletion.lean`
* Finite type, closed immersions, separatedness (EGA I, 10.13–10.15) —
  `FormalSchemes/TopFiniteType.lean`, `FormalSchemes/TopFiniteTypeHomTrans.lean`,
  `FormalSchemes/ClosedImmersion.lean`, `FormalSchemes/GeneralSeparatedScheme.lean`
* Completed tensor products and fibre products — `FormalSchemes/CompletedTensor.lean`,
  `FormalSchemes/GeneralFibreProductBothObject.lean`
* Group actions and their quotients — `FormalSchemes/ActionQuotient.lean`,
  `FormalSchemes/FreeActionQuotientFormalScheme.lean`
* The Tate annulus, the Tate chain and the Tate curve model — `FormalSchemes/TateAnnulus.lean`,
  `FormalSchemes/TateChainGlue.lean`, `FormalSchemes/TateCurveModel.lean`,
  `FormalSchemes/TateSeparatedScheme.lean`
* Compatible systems over the thickenings and their algebraization —
  `FormalSchemes/AdicSystem.lean`, `FormalSchemes/AdicSystemEquivalence.lean`,
  `FormalSchemes/AdicSystemAlgebraEquivalence.lean`
* Two-set Čech cohomology, quasi-coherent sections over affines, towers —
  `FormalSchemes/TwoCech.lean`, `FormalSchemes/SchemeTwoCech.lean`,
  `FormalSchemes/QcohSpecSections.lean`, `FormalSchemes/QcohTwoCech.lean`,
  `FormalSchemes/ModuleTower.lean`, `FormalSchemes/TwoCechTower.lean`,
  `FormalSchemes/ProjectiveLineTwist.lean`

## Status

* **No `sorry`, no axioms.** At `f2077bd`, `git grep -w sorry -- '*.lean'` has no hits, and no
  `axiom` declaration, `admit` or `native_decide` occurs in the library. Every declaration named
  in this README is a complete proof (the library has not been re-audited with `#print axioms`
  for this page).
* **Not proved** (open, stated honestly in the modules themselves):
  * the glued analogue of `FormalSpectrum.completionStructureSheafIso`, and the identification of
    the scheme glued from `PrincipalAffineCover.completionDatum` with the given scheme
    (`FormalSchemes/PrincipalCoverCompletionDatum.lean`, *What is not proved here*);
  * separatedness over `Spf R` after restricting the source to an open meeting several charts
    (`FormalSchemes/GeneralSeparatedHomRestrictOpen.lean`);
  * a Tate model of period `q` (the model here has period `q²`, see above).
* **Out of scope**: Raynaud generic fibres and the rigid-analytic side, étale morphisms and
  normalization of formal schemes, Grothendieck existence beyond the affine case (the
  two-set Čech, Mittag-Leffler and `ℙ¹` inputs above are in place; still missing are coherent
  sheaves on `ℙ¹_A` beyond the twists, Serre vanishing, finiteness over the Rees algebra and the
  theorem on formal functions), admissible blow-ups — see
  `docs/rigid-analytic-interface.md`.

## Use in the IUT programme

[`lana-agents/iut`](https://github.com/lana-agents/iut) does not require this library directly:
it enters `iut`'s `lake-manifest.json` as an inherited dependency of
[`tate-curves-theta`](https://github.com/lana-agents/tate-curves-theta), which requires it at
`51aa935` (the affine theory and the formal completion of an affine scheme; an ancestor of the
current `master`). No module of `tate-curves-theta` or `iut` imports `FormalSchemes` at that pin.
[`tempered-fundamental-groups`](https://github.com/lana-agents/tempered-fundamental-groups) is
designed on top of formal schemes (Lepage's tempered π₁ via formal models), but works with
algebraic `O`-models and their special fibres and does not import this library; its Blueprint (§2,
§7) lists what a literally formal-scheme version would need from here.

## Conventions and further documents

* `CONTRIBUTING.md` — the docstring citation convention this library is written to, and the line
  width rule. `scripts/citation_audit.py` is the instrument that enforces the mechanical half.
* `docs/signature-census-concl.md` — a census of the library's duplicate statements, by conclusion,
  with the repairs each finding received.
* `docs/rigid-analytic-interface.md` — the interface to the rigid-analytic generic fibre, which is
  out of scope for this project.

## References

* A. Grothendieck, J. Dieudonné, *Éléments de géométrie algébrique I*, Ch. 0 §7, §10 and Ch. I §10.
* The Stacks Project, [Formal Schemes](https://stacks.math.columbia.edu/tag/0AHY)
  (Tags 07E7, 0AHZ, 0AI5, 0AI7, 0AIL ff.).
* S. Bosch, *Lectures on Formal and Rigid Geometry*, Lecture Notes in Mathematics 2105 — the
  reference the Tate half of this library follows (Part B, §9).

License: Apache 2.0 (see LICENSE)
