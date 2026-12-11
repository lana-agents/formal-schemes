# Triage of open PRs in lana-agents/formal-schemes

Measured against `origin/master` = `3b9269f` (#829). All 52 open PRs are from the repo itself (no fork PRs), all target `master`.
Method: `git diff origin/master...PR`, `git merge-tree --write-tree` (every PR conflicts, since each is 90–790 commits behind), then each PR's new declarations were looked up on master by name and by the commit that first introduced them (`git log -S`).

**Result: 0 VALUABLE, 0 UNSURE, 52 SUPERSEDED/OBSOLETE.** Every PR's content is on master, either through a merged respin or through a later PR that delivered the same declarations. Where a name differs it is only because master took the redelivered or renamed form.
All 52 can be closed. Merge-conflict status ("clean merge?") is "no" for all and is moot.

Size = files changed, +added/−removed lines vs master (three-dot diff).

| PR | title (short) | class | reason / superseding ref | size | clean merge? | stack |
|---|---|---|---|---|---|---|
| 815 | closure_audit tree-census grammar (2214), respin | SUPERSEDED | #817 (`eec2a76`, issue 2214) is the merged census grammar; master's `closure_audit.py` has `census_spans`/`census_claims`, and later #823, #828, #831 extend it | 2f +336/−31 | no | respin of #814 |
| 814 | closure_audit tree-census grammar (2214) | SUPERSEDED | same as #815; #817 merged | 2f +249/−21 | no | superseded by #815, then #817 |
| 809 | refined datum `τ_symm` field (2198) | SUPERSEDED | the refined-overlap/`hσc`/`τ`-chain landed as #810 `d699026`, #816 `6d6fa6c`, #820 `249e13d`, #829. All 9 declarations are on master, and `RefinedOverlapTransition.lean` has been rewritten since | 2f +519/−39 | no | contains #808's commit; 808→809 |
| 808 | refined overlap transition symmetry law (2198) | SUPERSEDED | same as #809 (#810/#816/#820); all 5 declarations on master | 1f +286/−22 | no | base of #809 |
| 800 | `closure_audit.py --edge A:B` (2195) | SUPERSEDED | #801 `2875bd3` merged the `--edge` mode ("#800 with its leaf finding filed…"); #803 `a62112e` fixed it | 2f +292/−8 | no | — |
| 798 | refined overlap in the coarse chart (2148), respin3 | SUPERSEDED | #805 `66fa07e` is the merged final form; all 3 declarations on master | 1f +199/−5 | no | chain 784→786→790→798 (respins of each other) |
| 792 | R-algebra map of completed localizations carries basic opens (2193) | SUPERSEDED | #795 `b2c61da` (`AwayCompletionAlgHomBasicOpen.lean` on master; all 4 declarations present); #797/#799 prose follow-ups merged | 16f +254/−25 | no | — |
| 790 | refined overlap in the coarse chart, respin2 | SUPERSEDED | #805 `66fa07e`; same content as #798 | 1f +167/−10 | no | chain 784→786→790→798 |
| 788 | base transport as an R-algebra equivalence (2192), respin2 | SUPERSEDED | #787 `e58d70b` (merged; 4/4 declarations on master) plus #791 `a8fe30b` | 1f +127/−3 | no | respin of #787 (merged) |
| 786 | refined overlap in the coarse chart, respin | SUPERSEDED | #805 `66fa07e`; replaced by #790 and #798 | 1f +162/−10 | no | chain 784→786→790→798 |
| 784 | refined overlap in the coarse chart (original) | SUPERSEDED | #805 `66fa07e`; replaced by #786, #790 and #798 | 1f +144/−10 | no | chain 784→786→790→798 |
| 775 | pair-local separatedness criterion moves file (2180) | SUPERSEDED | `d4ab858` ("the pair-local separatedness criterion moves beside the `of_` lemma", issue 2148) did this; `isSeparated_iff_isClosed_range_chartCodiagonalMap` is in `GeneralSeparatedChartCodiagonal.lean` on master | 2f +102/−86 | no | — |
| 731 | repair three stale closure figures (2089) | SUPERSEDED | the figures it edits have moved on. Master has "forward closure of **185**" in `GeneralFibreProductBaseChangeOfAlgebraData.lean` (the PR's own target value) and the census tooling has been reworked several times since (#817…#831) | 2f +4/−4 | no | — |
| 683 | identity of a locally FG formal scheme is separated (1968) | SUPERSEDED | #685 `88195a6` (issue 1968); `FormalScheme.isSeparatedHom_id` is in `GeneralSeparatedHomIdentity.lean` on master, with `AwayCompletionAlgHomBasicOpen` etc. | 14f +261/−18 | no | — |
| 682 | docstring-signature checker scripts (1965) | SUPERSEDED | #684 `d5b911f` merged the same checker (`scripts/docstring_signature_scan.{py,lean}` exist on master), later extended by `7a8916b` | 2f +550/−0 | no | — |
| 662 | stalk comparison commutes with ideal change, respin2 (1922) | SUPERSEDED | #664 `577c67a` and #669 `ed66c29`; `CofinalAwayToAtPrimeSquare.lean` is on master | 24f +213/−34 | no | respin of #660 (explicit in its body) |
| 661 | restriction between basic opens commutes with ideal change (1923) | SUPERSEDED | #663 `4a7bcd5`; `CofinalAwayCompletionRestrict.lean` on master | 21f +304/−23 | no | sibling of #660/#662 |
| 660 | stalk comparison commutes with ideal change (1922) | SUPERSEDED | #664 `577c67a`; its own body says #662 supersedes it | 23f +200/−27 | no | superseded by #662 |
| 657 | stalk comparison target independent of ideal of definition (1924) | SUPERSEDED | #659 `97f9398`; `StructureSheafStalkCofinalTarget.lean` on master, all 10 declarations present | 2f +208/−0 | no | — |
| 634 | five prose repairs after #633 (1883) | SUPERSEDED | `207fb18` ("Ultrapower second-witness declaration count…", issue 1886) did the same repair; master already says "one `abbrev` and ten theorems" and cites `dvd_of_intCast_dvd_intCast_algInt` | 1f +23/−15 | no | — |
| 609 | Dedekind: finitely many prime ideals (1808), redo | SUPERSEDED | #610 `11e41fd`, #611 `97d93b9`; master's `StructureSheafStalkPowerSeriesDedekind.lean` has every theorem of the PR plus more (`…At_of_primeIdeals`, `isStalkLimit_…_iff_finite_primeIdeals`) | 3f +439/−13 | no | contains #607 (4 commits) + 1; 607→609 |
| 607 | Dedekind: finitely many prime ideals (1808) | SUPERSEDED | same; #609 supersedes it | 3f +409/−13 | no | base of #609 |
| 604 | denominator condition is "some R[1/m] is a field" (1807) | SUPERSEDED | #606 `6403d0a` (merged) and `0d3cd61` (the `IsField` criterion); `surjective_awayToFractionRing_iff_isField` is on master | 1f +209/−15 | no | — |
| 593 | space half of hypothesis 4 moves to the chain (1775) | SUPERSEDED | #594 `139037f` (merged); `TateInvNodeChartSpaceHalf.lean`, `TopCatIsoOpenMap.lean`, `isOpenMap_base_restrictπ` on master | 7f +417/−16 | no | — |
| 575 | overlap condition follows from adic-sections witness (1717) | SUPERSEDED | `3527667` ("the overlap condition is a theorem, so the adic-sections construction takes one witness and `hov` goes") and #578 `f7ebf20`; `AdicSectionsLocallyFG.overlapAdic` is in `AdicSectionsChart.lean` on master (the PR's separate `AdicSectionsOverlap.lean` was folded in) | 4f +460/−1 | no | — |
| 564 | candidate morphism into node chart's Spf, constructed (1692) | SUPERSEDED | #567 `ce8f585` (gluing construction over a supplied chart family) and #569 `e251cae`; `SpfHomContinuity` is on master; the node-chart morphism followed in #565/#566. The PR's three missing names (`nodeChartCandidateHom`…) were not kept, as the construction was reorganised | 5f +362/−7 | no | not stacked |
| 560 | node chart as one invariant morphism, descended (1676) | SUPERSEDED | #562 `bda942e` (same title) merged; `TateInvNodeChartDescent*.lean` and `nodeChartSaturationFormalScheme_locallyFG` on master | 3f +496/−0 | no | contains #558 (1 commit); 558→560 |
| 558 | `hnode` ⇔ restricted quotient affine formal (1197) | SUPERSEDED | #561 `b8369a8` (merged); `TateInvNodeChartRestrictedQuotient.lean` on master | 2f +270/−0 | no | base of #560 |
| 547 | stalk of O_{Spf R} generated by basic-open sections (1629) | SUPERSEDED | #549 `bcbc1a2` is the redelivery ("redelivery of #547"); `StructureSheafStalkBasicOpen.lean` on master | 3f +162/−4 | no | — |
| 531 | `IsAdicRing.mul` short proof, keep `IsHausdorff.of_le` (1585) | OBSOLETE | master took the short proof (`IsAdicRing.mul` via `IsAdicRing.of_isCofinal`) but went the other way on the policy this PR defends: #533 `7a55b14` removed the downward `IsHausdorff` transfer as Mathlib's own, so the PR's "stays" prose would now be false | 1f +37/−31 | no | — |
| 487 | affine scheme is Spf of its discrete ring (1336) | SUPERSEDED | #489 `c0b80a6` / #491 / #496 `da5bafa`; `SpfDiscrete.lean` is on master | 3f +290/−1 | no | — |
| 481 | sixteen duplicated declarations become three (1400) | SUPERSEDED | the duplicates are gone on master: only `uliftBool_not_pairwise_distinct` (in `Gluing.lean`) remains; the `*Bool_not_pairwise_distinct` copies were removed by #483 `997f657` and neighbouring dedups; `algHom_mapIdeal_isAdicHom` and `exists_sub_algebraMap_mem_idealOfDefinition` each have a single copy | 22f +133/−236 | no | — |
| 477 | two-patch chart overlap from Mathlib's topological gluing (1390) | SUPERSEDED | `20cf627` ("the two-patch chart overlap comes from Mathlib's topological gluing too") did it; `GlueData.preimage_range_ι` is in `GlueDataImageInter.lean` | 2f +45/−43 | no | follow-up to #476 (merged `1145927`) |
| 474 | image of `X_{/Y} ⟶ X` at an arbitrary index (1386) | SUPERSEDED | #475 `2bdef55`, #538 `3f7db80`; `ChartedCompletionRange.lean` on master | 3f +179/−3 | no | — |
| 447 | node chart legs and left-regularity (1284) | SUPERSEDED | #449 `8870ab2` ("forward legs at an arbitrary element…and the Noetherian instance") and #448 `ae7a1a3`; regularity lives in `TateInvNodeChartBaseRegular.lean` / `AwayCompletionRegular.lean` as `…_algebraMap_iff` | 4f +456/−3 | no | — |
| 382 | cover-independence as `Equiv`, EGA I 10.6.10 non-affine (1100) | SUPERSEDED | #383 `a42a523`; `thickeningRestrictionEquivNonAffine`, `nonAffineFamilyLRS` in `SpfHomNonAffineWitness.lean` on master | 2f +86/−18 | no | — |
| 348 | geometric form of colimit property existence half (1007) | SUPERSEDED | #349 `678113a`, #354 `332ce9e`; `existsUnique_thickeningMap_comp_of_specHom` is in `IndSchemeColimitEquiv.lean` | 2f +214/−0 | no | — |
| 309 | three-chart open cover over its ambient Spf A (862) | SUPERSEDED | #310 `01242f8` (merged, same issue) and #314; `ambientStructMap`/`ambientStructHom` on master; PR's `coverMap` naming was not kept | 2f +310/−0 | no | — |
| 301 | separatedness independent of presentation (840) | SUPERSEDED | #302 `ffb3bbf`; `GeneralSeparatedPresentation.lean` and `AwayBaseChangeSeparated.lean` on master | 3f +286/−0 | no | — |
| 300 | general fibre product unique up to canonical iso (839) | SUPERSEDED | #299 `6e3b8b8` (merged) delivers `compareHom` and the round trips, in `GeneralFibreProductCompare.lean` | 4f +615/−0 | no | contains #297's commits (297→300) |
| 298 | general fibre product adic over base (833) | SUPERSEDED | duplicate of #297; delivered by #299 `6e3b8b8` (`generalFibreProduct_locallyFG` in `BothDatumFibreAdicOverBase.lean`) | 2f +166/−0 | no | alternative to #297; do not land with it |
| 297 | general fibre product adic over its own base (832) | SUPERSEDED | #299 `6e3b8b8` (`fibreLiftAdic_self`, `BothDatumFibreAdicOverBase.lean`, `GeneralFibreProductLiftAdicSelf.lean` on master) | 3f +387/−0 | no | base of #300 |
| 268 | tensored Tate two-chart overlap is a single chart (738) | SUPERSEDED | #269 `8951a84`; `TateTensorOverlapChartIso.lean` on master | 2f +244/−0 | no | — |
| 262 | Tate two-chart overlap summands affine (703) | SUPERSEDED | #267 `ee29595`; `TateOverlapSummandAffine.lean` (`annulusOverlapSummandX`) on master | 2f +249/−0 | no | — |
| 254 | nested basic-open chart naturality (609) | SUPERSEDED | #256 `09845eb`, #265; `AwayCompletionNestedNaturality.lean` on master. The PR's `congrIdealAlg_mapCompletion` is absent but is the only name, and `mapCompletion_congr…` plays its role | 2f +326/−0 | no | — |
| 201 | reroute Tate curve gluing onto 𝔾m-inversion (441) | SUPERSEDED | #199 `85ca322` and #200 `1494b31`; master's `TateCurveModel.lean` already glues with `annulusChartTransitionInvSpf` | 1f +26/−18 | no | — |
| 151 | `t'` and `t_fac` of four-chart Tate self-product (301) | SUPERSEDED | #153 `a7afdf4`, #171 `4a341fe`; `TateSelfProductGlueTPrime.lean` is on master | 2f +258/−0 | no | — |
| 130 | second projection of two-patch fibre product (236) | SUPERSEDED | #131 `ae5b5f0` and #143 `3128fd4`; `TwoPatchFibreProductProjection.lean` has `twoPatchFibreProductPr₂` | 2f +167/−0 | no | — |
| 99 | Tate chain: large-period freeness, \|n\|≥2 (135) | SUPERSEDED | #101 `3a45a49` (full freeness) and #250 `634b24b`; `TateFreeness.lean`, `TateFreenessAdjacent.lean` on master | 2f +101/−0 | no | duplicate of #98 |
| 98 | Tate chain: freeness away from neighbouring translates (135) | SUPERSEDED | same as #99 | 2f +101/−0 | no | duplicate of #99 |
| 92 | Tate chain: q^ℤ-action group hom and proper discontinuity (135) | SUPERSEDED | #95 `ec2a769` (`tateShiftAut`, `TateAction.lean` on master, with `ι_tateShiftAut_zpow`, `ActionDiscontinuous.lean`) | 2f +173/−0 | no | — |
| 52 | Spf–Γ converse (b): basic-open computation rule (157) | SUPERSEDED | #85/#91/#94 (`10c93c8`, "close the arbitrary-morphism component identification via continuity") and #112 delivered issue 157 step (b). `SpfGammaSheaf.lean` was not kept | 2f +125/−0 | no | — |

## VALUABLE PRs in recommended landing order

None. Every open PR is SUPERSEDED or OBSOLETE, so all 52 can be closed.

## Notes for the manager

* **Stacks / duplicate groups** (close all members):
  * 808 → 809, which contains #808's commit.
  * 784 → 786 → 790 → 798, successive respins of one slice, all superseded by #805.
  * 814 and 815, respin pair; #817 merged.
  * 657, 660, 661, 662, with #662 respinning #660; all merged under #659, #663, #664 and #669.
  * 604, 607 → 609, with #609 containing #607's four commits. Master has all of it, plus more.
  * 558 → 560, with #560 containing #558's commit. Both merged as #561 and #562.
  * 297 → 300, with #300 containing #297's commits. #298 is a parallel duplicate of #297.
  * 98 and 99, duplicates of each other.
* The only classification that is a judgement call and not a straight "already merged" is **#531**, which is OBSOLETE: master kept its code change but reversed its documentation policy.
* **#564** and **#309** are the two PRs whose own names did not survive (`nodeChartCandidateHom`, `coverMap`). The same mathematics was merged under other names, so I rated them SUPERSEDED. If the manager wants a belt-and-braces check, compare #564's `globalSectionsHom_nodeChartCandidateHom` and #309's `coverMap_comp_ambientStructMap` against `GlueHomToSpf.lean` and `ThreeChartCoverAmbient`-era files (#310, #314).
* The "superseding commit" hashes come from `git log -S<symbol>` on `origin/master`: the first commit that introduced a main declaration of the PR. I did not build any of this.
