module

@[expose] public section

/-!
# Palomar / Comparator Challenge Specification: The Four Color Theorem

This file (`Challenge.lean`) is the self-contained top-level challenge specification for the
Lean 4 formalization of the Four Color Theorem (both combinatorial hypermaps and the analytic
$\mathbb{R}^2$ plane), following the Palomar Registry and Lean FRO `Comparator` conventions:
- **Zero `import` lines** (depends solely on Lean 4's built-in prelude, with no external or local
  module imports, macros, custom notations, or attributes).
- Defines the complete mathematical specification (`namespace Spec ... end Spec`, identical to
  `Spec.lean`) and states both `four_color_theorem` and `four_color_real_plane` with `sorry`.
  The unconditional proofs are provided in `Solution.lean`.

## Core Mathematical Specification Summary
- **`Spec.Hypermap`**:
  An orientable combinatorial map (involutive hypermap) consists of a dart type `Dart : Type`
  equipped with three invertible permutations `edge, node, face : Spec.Perm Dart` satisfying
  the edge involution law `∀ d, edge.f (edge.f d) = d` (`e² = id`) and the topological
  triangular composition identity `∀ d, edge.f (node.f (face.f d)) = d` (`e ∘ n ∘ f = id`).
- **`Spec.IsCompleteDarts H darts`**:
  A finite list `darts : List H.Dart` enumerates the dart type of `H` when
  `darts.Nodup ∧ (∀ d : H.Dart, d ∈ darts) ∧ darts ≠ []`.
- **`Spec.IsPlanar H darts`**:
  Combinatorial Euler genus-0 planarity (`V - E + F = 2 * C`) over the node, edge,
  and face cycle orbits and connected components of `H` on `darts` with `fuel := darts.length`.
- **`Spec.Hypermap.isBridgeless H darts`**:
  Every dart `d ∈ darts` has opposite edge dart `H.edge.f d` in a distinct face orbit
  (excluding both bridges/isthmuses and degenerate 1-dart fixed-point edges).
- **`Spec.MapColoring H`**:
  A proper 4-coloring (`Spec.Color = {c0, c1, c2, c3}`) of the faces of `H` (constant on each
  `face` orbit and assigning distinct colors across every `edge` pair `d` and `H.edge.f d`).
- **`Spec.SimpleMap m` & `Spec.ColorableWith 4 m`**:
  Gonthier-style planar map specification over Dedekind reals `Spec.Real` and `Spec.Point := Real × Real`:
  a symmetric, transitive map `m : Point → Point → Prop` whose classes are open and connected
  admits a 4-class coarsening `k` preserving `Adjacent` (shared `notCorner` closure boundary points).
-/

namespace Spec

/-- A bijection (invertible permutation) on a type `D`. -/
structure Perm (D : Type) where
  f : D → D
  inv : D → D
  left_inv : ∀ x, inv (f x) = x
  right_inv : ∀ x, f (inv x) = x

def Perm.symm {D : Type} (p : Perm D) : Perm D :=
  { f := p.inv, inv := p.f, left_inv := p.right_inv, right_inv := p.left_inv }

def Perm.one {D : Type} : Perm D :=
  { f := id, inv := id, left_inv := fun _ => rfl, right_inv := fun _ => rfl }

instance {D : Type} : Inhabited (Perm D) := ⟨Perm.one⟩

/-- An orientable combinatorial map (involutive hypermap) via three permutations on darts. -/
structure Hypermap where
  Dart : Type
  edge : Perm Dart
  node : Perm Dart
  face : Perm Dart
  edge_involution : ∀ d, edge.f (edge.f d) = d
  edge_node_face_id : ∀ d, edge.f (node.f (face.f d)) = d

namespace Hypermap

variable (H : Hypermap)

theorem node_face_edge_id (d : H.Dart) : H.node.f (H.face.f (H.edge.f d)) = d := by
  have h := H.edge_node_face_id (H.edge.f d)
  have h2 : H.edge.f (H.edge.f (H.node.f (H.face.f (H.edge.f d)))) = H.edge.f (H.edge.f d) := by rw [h]
  rw [H.edge_involution, H.edge_involution] at h2
  exact h2

theorem face_edge_node_id (d : H.Dart) : H.face.f (H.edge.f (H.node.f d)) = d := by
  have h := node_face_edge_id H (H.node.f d)
  have h2 : H.node.inv (H.node.f (H.face.f (H.edge.f (H.node.f d)))) = H.node.inv (H.node.f d) := by rw [h]
  rw [H.node.left_inv, H.node.left_inv] at h2
  exact h2

/-- The topological dual of a hypermap (`Faces ↔ Nodes`). -/
def dual : Hypermap where
  Dart := H.Dart
  edge := H.edge
  node := Perm.symm H.face
  face := Perm.symm H.node
  edge_involution := H.edge_involution
  edge_node_face_id := fun d => by
    have h := face_edge_node_id H (H.node.inv d)
    rw [H.node.right_inv] at h
    have h2 : H.face.inv (H.face.f (H.edge.f d)) = H.face.inv (H.node.inv d) := by rw [h]
    rw [H.face.left_inv] at h2
    have h3 : H.edge.f (H.edge.f d) = H.edge.f (H.face.inv (H.node.inv d)) := by rw [h2]
    rw [H.edge_involution] at h3
    exact h3.symm

end Hypermap

section Orbits
variable {D : Type} [BEq D]

def getOrbitAux (p : Perm D) (start current : D) (acc : List D) : Nat → List D
  | 0 => current :: acc
  | fuel' + 1 =>
    let nxt := p.f current
    if nxt == start then current :: acc else getOrbitAux p start nxt (current :: acc) fuel'

def getOrbit (p : Perm D) (fuel : Nat) (d : D) : List D := getOrbitAux p d d [] fuel

def countOrbitsAux (p : Perm D) (fuel : Nat) : Nat → List D → Nat
  | 0, _ | _ + 1, [] => 0
  | steps + 1, d :: ds =>
    let orb := getOrbit p fuel d
    1 + countOrbitsAux p fuel steps (ds.filter (fun x => !(orb.contains x)))

def countOrbits (p : Perm D) (fuel : Nat) (l : List D) : Nat := countOrbitsAux p fuel l.length l
end Orbits

namespace Hypermap
variable (H : Hypermap) [BEq H.Dart]

def getComponentAux (queue visited : List H.Dart) : Nat → List H.Dart
  | 0 => visited
  | fuel' + 1 =>
    match queue with
    | [] => visited
    | d :: ds =>
      if visited.contains d then getComponentAux ds visited fuel'
      else getComponentAux (H.edge.f d :: H.edge.inv d :: H.node.f d :: H.node.inv d :: ds) (d :: visited) fuel'

def getComponent (fuel : Nat) (d : H.Dart) : List H.Dart :=
  getComponentAux H [d] [] (5 * fuel + 1)

def countComponentsAux (fuel : Nat) : Nat → List H.Dart → Nat
  | 0, _ | _ + 1, [] => 0
  | steps + 1, d :: ds =>
    let comp := getComponent H fuel d
    1 + countComponentsAux fuel steps (ds.filter (fun x => !(comp.contains x)))

def countComponents (fuel : Nat) (l : List H.Dart) : Nat := countComponentsAux H fuel l.length l

/-- Euler genus-0 planarity check: `V - E + F = 2 * C`. -/
def isPlanar (fuel : Nat) (darts : List H.Dart) : Bool :=
  let eulerChar := (countOrbits H.node fuel darts : Int) - (countOrbits H.edge fuel darts : Int) + (countOrbits H.face fuel darts : Int)
  eulerChar == 2 * (countComponents H fuel darts : Int)

def sameVertex (d1 d2 : H.Dart) (fuel : Nat) : Bool := (getOrbit H.node fuel d1).contains d2
def sameFace (d1 d2 : H.Dart) (fuel : Nat) : Bool := (getOrbit H.face fuel d1).contains d2
def areAdjacentDarts (d1 d2 : H.Dart) (fuel : Nat) : Bool := sameVertex H (H.edge.f d1) d2 fuel
def isBridge (d : H.Dart) (fuel : Nat) : Bool := sameFace H d (H.edge.f d) fuel

/-- A hypermap is bridgeless if no dart's opposite edge dart lies in the same face orbit. -/
def isBridgeless (darts : List H.Dart) (fuel : Nat := darts.length) : Prop :=
  ∀ d ∈ darts, isBridge H d fuel = false

end Hypermap

/-- The palette of four colors. -/
inductive Color | c0 | c1 | c2 | c3 deriving DecidableEq, Repr
instance : Inhabited Color := ⟨Color.c0⟩

namespace Hypermap
variable (H : Hypermap)

/-- A valid 4-coloring of the faces of a hypermap. -/
structure FaceColoring where
  color : H.Dart → Color
  face_invariant : ∀ d, color (H.face.f d) = color d
  edge_proper : ∀ d, color (H.edge.f d) ≠ color d

/-- A valid 4-coloring of the vertices (nodes) of a hypermap. -/
structure VertexColoring where
  color : H.Dart → Color
  node_invariant : ∀ d, color (H.node.f d) = color d
  edge_proper : ∀ d, color (H.edge.f d) ≠ color d

end Hypermap

abbrev MapColoring (H : Hypermap) := Hypermap.FaceColoring H

/-- A list of darts is complete for `H` if it is duplicate-free, exhaustive, and non-empty. -/
def IsCompleteDarts (H : Hypermap) (darts : List H.Dart) : Prop :=
  darts.Nodup ∧ (∀ d : H.Dart, d ∈ darts) ∧ darts ≠ []

/-- A hypermap is planar if its Euler characteristic equals `2 * components`. -/
def IsPlanar (H : Hypermap) [BEq H.Dart] (darts : List H.Dart) (fuel : Nat := darts.length) : Prop :=
  Hypermap.isPlanar H fuel darts = true

/-!
## Analytic $\mathbb{R}^2$ Four Color Theorem Specification
-/

/-- Canonical reduced fractions `p / q` with `q > 0` and `gcd |p| q = 1`. -/
structure Rat where
  num : Int
  den : Nat
  den_pos : 0 < den
  reduced : Nat.gcd num.natAbs den = 1

/-- Strict order on reduced rationals. -/
def Rat.lt (p q : Rat) : Prop :=
  p.num * Int.ofNat q.den < q.num * Int.ofNat p.den

/-- Classic Dedekind lower cuts of `ℚ`: nonempty, bounded above, downward-closed, no maximum. -/
structure Real where
  cut      : Rat → Prop
  nonempty : ∃ q : Rat, cut q
  bounded  : ∃ u : Rat, ∀ q : Rat, cut q → Rat.lt q u
  lower    : ∀ q r : Rat, Rat.lt r q → cut q → cut r
  isOpen   : ∀ q : Rat, cut q → ∃ r : Rat, Rat.lt q r ∧ cut r

/-- Strict order on Dedekind reals (`x < y`). -/
def Real.lt (x y : Real) : Prop := ∃ q : Rat, y.cut q ∧ ¬ x.cut q

abbrev Point  := Real × Real
abbrev Region := Point → Prop
abbrev Map    := Point → Region

/-- Open axis-aligned rectangle `(x1, x2) × (y1, y2)` in `ℝ²`. -/
def OpenRect (x1 x2 y1 y2 : Real) : Region :=
  fun (x, y) => Real.lt x1 x ∧ Real.lt x x2 ∧ Real.lt y1 y ∧ Real.lt y y2

/-- A planar region is open if every point lies in an open rectangle contained in it. -/
def IsOpen (r : Region) : Prop :=
  ∀ z, r z → ∃ x1 x2 y1 y2, OpenRect x1 x2 y1 y2 z ∧ ∀ w, OpenRect x1 x2 y1 y2 w → r w

/-- Topological closure of a planar region. -/
def Closure (r : Region) : Region :=
  fun z => ∀ u : Region, IsOpen u → u z → ∃ w, u w ∧ r w

/-- Topological connectedness: no nontrivial partition by two open sets. -/
def IsConnected (r : Region) : Prop :=
  ∀ u v : Region, IsOpen u → IsOpen v → (∀ z, r z → u z ∨ v z) →
    (∃ z, r z ∧ u z) → (∃ z, r z ∧ v z) → ∃ z, r z ∧ u z ∧ v z

/-- A map is a symmetric, transitive partial equivalence relation whose classes are regions. -/
structure PlainMap (m : Map) : Prop where
  symm  : ∀ z1 z2, m z1 z2 → m z2 z1
  trans : ∀ z1 z2 z3, m z1 z2 → m z2 z3 → m z1 z3

/-- Every region is open and connected (allowing unbounded or infinitely many regions). -/
structure SimpleMap (m : Map) : Prop extends PlainMap m where
  isOpen      : ∀ z, IsOpen (m z)
  isConnected : ∀ z, IsConnected (m z)

/-- Domain of a map (points belonging to their own region). -/
def inMap (m : Map) : Region := fun z => m z z

/-- `m` has at most `n` regions. -/
def AtMostRegions (n : Nat) (m : Map) : Prop :=
  ∃ f : Nat → Point, ∀ z, inMap m z → ∃ i, i < n ∧ m (f i) z

/-- Submap of regions whose closure contains `z`. -/
def cornerMap (m : Map) (z : Point) : Map := fun z1 z2 => m z1 z2 ∧ Closure (m z1) z

/-- A point `z` is not a multi-region corner if at most two regions contain `z` in their closure. -/
def notCorner (m : Map) (z : Point) : Prop := AtMostRegions 2 (cornerMap m z)

/-- Common boundary points of the regions of `z1` and `z2`. -/
def border (m : Map) (z1 z2 : Point) : Region := fun z => Closure (m z1) z ∧ Closure (m z2) z

/-- Two regions are adjacent if their closures share a non-corner boundary point. -/
def Adjacent (m : Map) (z1 z2 : Point) : Prop := ∃ z, notCorner m z ∧ border m z1 z2 z

/-- A proper map coloring coarsens `m` without merging adjacent distinct regions. -/
structure MapColoringR2 (m k : Map) : Prop extends PlainMap k where
  sub_domain : ∀ z, inMap k z → inMap m z
  covers     : ∀ z w, m z w → k z w
  proper_adj : ∀ z1 z2, k z1 z2 → Adjacent m z1 z2 → m z1 z2

/-- `m` is colorable with at most `n` colors. -/
def ColorableWith (n : Nat) (m : Map) : Prop :=
  ∃ k : Map, MapColoringR2 m k ∧ AtMostRegions n k

end Spec

/-- The Four Color Theorem (Challenge Specification). -/
theorem four_color_theorem (H : Spec.Hypermap) [DecidableEq H.Dart] (darts : List H.Dart)
    (h_complete : Spec.IsCompleteDarts H darts)
    (h_planar : Spec.IsPlanar H darts)
    (h_bridgeless : Spec.Hypermap.isBridgeless H darts) :
    Nonempty (Spec.MapColoring H) := sorry

/-- The Topological (Analytic $\mathbb{R}^2$) Four Color Theorem (Challenge Specification). -/
theorem four_color_real_plane (m : Spec.Map) (h : Spec.SimpleMap m) :
    Spec.ColorableWith 4 m := sorry
