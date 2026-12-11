Independent review of lana-agents/formal-schemes PR #829 at 5a656e2e9c4d82e91445d68a60da9b77ef7dc83c

## Scope
Changes one file, `FormalSchemes/RefinedOverlapTransition.lean`: it adds two theorems,
`FormalSpectrum.nestedOfLe_crossChart_furtherLocFst` and `…_furtherLocSnd`, and edits the module prose to match.
The head is a merge of master into the PR commit de8c247; the merge only brings in master's header/linter change to this file.

## Statements
- Each theorem is an equality of R-algebra maps out of `B{1/f₁}` (resp. `B{1/f₂}`):
  `(N_{f,w}⁻¹ ≫ N_{f₁f₂,w}) ∘ toAlgHom = toAlgHom ∘ furtherLocFst/Snd`.
  The bottom map is the further-localization leg at the coarse elements, not the identity. So the
  statement is not vacuous and not true by definition. It says what the comparison Φ does on the structural image.
- Hypotheses: `hI : I.FG` and two basic-open containments. These are the ones needed for the nested
  equivalences to exist. Nothing smuggled in. `h1` is redundant given `h12`, and the docstring says so and
  explains why the binder is kept, which is reasonable.
- Proofs: the rigidity lemma `algHom_eq_of_algebraMap` plus `symm_apply_eq` and the existing `…_algebraMap` simp facts. Clean.

## Trust / hygiene
- No `sorry`/`admit`/`native_decide`/new `axiom`, and no `set_option` linter disabling in the file.
- `#print axioms` for both: `[propext, Classical.choice, Quot.sound]`.
- Built locally: `lake build FormalSchemes.RefinedOverlapTransition` succeeds (2720 jobs), no warnings.

## Prose
- The docstrings match the code (Fst/Snd sides, the role of `h1`, the proof route).
- The module doc's "Main results", the naturality section, "What is *not* proved here" and "Placement"
  are updated consistently: sixteen→eighteen general declarations, and the deferred "move with the cross-chart
  square" decision is now taken.
- `scripts/closure_audit.py --tree`: **30 MISMATCH on both master and this head**, with the same set.
  The eight in this file are on paragraphs this PR does not touch (census sizes 586/587 vs 647, from the tree growing
  on master). So the PR adds no checkable mismatch. These stale figures are a separate, pre-existing
  repair and do not block this PR.
- Non-blocking nit: the PR description's figures (move costs 27/20/28, stub 48/45) disagree with the file
  (28/21/29, 49/46). The file's are the later re-measurement. The whole-move figures in the file were taken on an
  older base and cannot be checked by a shipped mode, so they should be read as approximate.

## Superseded?
- `git grep crossChart origin/master`: nothing. No other open PR adds these squares. #827 touches the same
  file but only to repair prose (issue 2232) and does not overlap in content.

VERDICT: APPROVE 5a656e2e9c4d82e91445d68a60da9b77ef7dc83c
