module

public import Spec
import FourColorTheorem.Math.MainTheorem
import FourColorTheorem.Math.SpecBridge
import FourColorTheorem.RealPlane.CompactnessInfinite

@[expose] public section

/-!
# Palomar / Comparator Solution Module: The Four Color Theorem

`four_color_theorem` and `four_color_real_plane` below have the *identical* names, universe
levels, and types as `Challenge.four_color_theorem` and `Challenge.four_color_real_plane`
(hypothesis-free, zero-import `Challenge.lean`) and are proved unconditionally using only the
standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

/-- **The Four Color Theorem** (unconditional Solution matching `Challenge.four_color_theorem`). -/
theorem four_color_theorem (H : Spec.Hypermap) [DecidableEq H.Dart] (darts : List H.Dart)
    (h_complete : Spec.IsCompleteDarts H darts)
    (h_planar : Spec.IsPlanar H darts)
    (h_bridgeless : Spec.Hypermap.isBridgeless H darts) :
    Nonempty (Spec.MapColoring H) :=
  SpecBridge.four_color_theorem_spec H darts h_complete h_planar h_bridgeless

/-- **The Topological $\mathbb{R}^2$ Four Color Theorem** (unconditional Solution matching
`Challenge.four_color_real_plane`). -/
theorem four_color_real_plane (m : Spec.Map) (h : Spec.SimpleMap m) :
    Spec.ColorableWith 4 m :=
  RealPlane.four_color_real_plane m h

/--
info: 'four_color_theorem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms four_color_theorem

/--
info: 'four_color_real_plane' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms four_color_real_plane
