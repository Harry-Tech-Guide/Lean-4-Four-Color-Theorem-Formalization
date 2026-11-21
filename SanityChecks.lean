module

public import Challenge

@[expose] public section

/-!
# Semantic Non-Vacuity & Sharpness Sanity Checks (`SanityChecks.lean`)

This standalone verification module proves eight semantic sanity checks confirming
that both the combinatorial hypermap specification and the analytic $\mathbb{R}^2$
specification in `Challenge.lean` / `Solution.lean` are neither vacuously false on
the left of the implication nor trivially true on the right:

1. **Non-Vacuity of Planarity (Existence):**
   Explicit construction of the tetrahedral planar triangulation `K4_hypermap` ($K_4$ on 12 darts,
   4 vertices, 6 edges, 4 triangular faces) and constructive proof that it satisfies
   `Spec.IsCompleteDarts`, `Spec.IsPlanar`, `Spec.Hypermap.isBridgeless`, and `Nonempty (Spec.MapColoring K4_hypermap)`.
2. **Non-Triviality of Planarity (Exclusion):**
   Explicit construction of the complete graph $K_5$ as a 20-dart hypermap `K5_hypermap` (5 vertices,
   10 edges connecting all vertex pairs) and proof that `¬ Spec.IsPlanar K5_hypermap K5_darts`,
   together with Euler's triangulation edge bound $E \le 3V - 6$.
3. **Sharpness of Coloring (3-Color Counterexample):**
   Parameterized $k$-coloring definitions `VertexColoringK` and `FaceColoringK` (proven equivalent
   to `Spec.Hypermap.VertexColoring` and `Spec.MapColoring` at $k = 4$), and proof that the planar
   tetrahedron `K4_hypermap` is NOT 3-colorable (`¬ Nonempty (VertexColoringK K4_hypermap 3)` and
   `¬ Nonempty (FaceColoringK K4_hypermap 3)`).
4. **Sharpness of Coloring (4-Color Non-Planar Counterexample):**
   Proof that the non-planar hypermap `K5_hypermap` is NOT 4-colorable
   (`¬ Nonempty (Spec.Hypermap.VertexColoring K5_hypermap)` and
   `¬ Nonempty (Spec.MapColoring K5_hypermap.dual)`).
5. **Analytic $\mathbb{R}^2$ Dedekind Completeness & Order-Embedding:**
   Proof that `Spec.Rat` embeds order-isomorphically into `Spec.Real` (`r2_ofRat_lt_iff`) and
   that every nonempty bounded-above subset of `Spec.Real` has a least upper bound (`r2_real_has_sup`).
6. **Corner Sharpness in $\mathbb{R}^2$ (`quadrantMap`):**
   Four open quadrants meeting at `(0, 0)` form a valid `Spec.SimpleMap` (`quadrantMap_simple`)
   that is `Spec.ColorableWith 2` (`quadrantMap_colorable2`) because `(0, 0)` fails `notCorner`.
7. **Planar $K_4$ 4-Color Sharpness in $\mathbb{R}^2$ (`brickK4Map`):**
   Four mutually adjacent open brick regions form a valid `Spec.SimpleMap` (`brickK4Map_simple`)
   that is NOT `Spec.ColorableWith 3` (`brickK4Map_not_colorable3`).
8. **Infinite-Region Witness in $\mathbb{R}^2$ (`stripMap`):**
   Countably infinitely many open unbounded vertical strips $(k, k+1) \times \mathbb{R}$ form a valid
   `Spec.SimpleMap` (`stripMap_simple`) that violates `Spec.AtMostRegions n` for every `n : Nat`
   (`stripMap_infinite`).
-/

namespace SanityChecks
open Spec

/-!
## Parameterized $k$-Coloring Specification & Equivalence at $k = 4$
-/

/-- A proper $k$-coloring of the vertices (node orbits) of a hypermap `H`. -/
structure VertexColoringK (H : Spec.Hypermap) (k : Nat) where
  color : H.Dart → Fin k
  node_invariant : ∀ d, color (H.node.f d) = color d
  edge_proper : ∀ d, color (H.edge.f d) ≠ color d

/-- A proper $k$-coloring of the faces (face orbits) of a hypermap `H`. -/
structure FaceColoringK (H : Spec.Hypermap) (k : Nat) where
  color : H.Dart → Fin k
  face_invariant : ∀ d, color (H.face.f d) = color d
  edge_proper : ∀ d, color (H.edge.f d) ≠ color d

def colorToFin4 : Spec.Color → Fin 4
  | Spec.Color.c0 => ⟨0, by decide⟩
  | Spec.Color.c1 => ⟨1, by decide⟩
  | Spec.Color.c2 => ⟨2, by decide⟩
  | Spec.Color.c3 => ⟨3, by decide⟩

def fin4ToColor (x : Fin 4) : Spec.Color :=
  match x.val with
  | 0 => Spec.Color.c0
  | 1 => Spec.Color.c1
  | 2 => Spec.Color.c2
  | _ => Spec.Color.c3

theorem colorToFin4_inj (a b : Spec.Color) (h : colorToFin4 a = colorToFin4 b) : a = b := by
  cases a <;> cases b <;> first | rfl | contradiction

theorem fin4ToColor_inj (a b : Fin 4) (h : fin4ToColor a = fin4ToColor b) : a = b := by
  rcases a with ⟨av, ha⟩
  rcases b with ⟨bv, hb⟩
  revert h
  match av, bv with
  | 0, 0 => intro _; rfl
  | 1, 1 => intro _; rfl
  | 2, 2 => intro _; rfl
  | 3, 3 => intro _; rfl
  | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 2 | 1, 3 | 2, 0 | 2, 1 | 2, 3 | 3, 0 | 3, 1 | 3, 2 =>
    intro h; cases h
  | n + 4, _ => omega
  | _, n + 4 => omega

/-- Equivalence between `Spec.Hypermap.VertexColoring H` and `VertexColoringK H 4`. -/
theorem vertexColoring_iff_k4 (H : Spec.Hypermap) :
    Nonempty (Spec.Hypermap.VertexColoring H) ↔ Nonempty (VertexColoringK H 4) := by
  constructor
  · rintro ⟨vc⟩
    refine ⟨{
      color := fun d => colorToFin4 (vc.color d)
      node_invariant := fun d => by rw [vc.node_invariant d]
      edge_proper := fun d h => vc.edge_proper d (colorToFin4_inj _ _ h)
    }⟩
  · rintro ⟨vck⟩
    refine ⟨{
      color := fun d => fin4ToColor (vck.color d)
      node_invariant := fun d => by rw [vck.node_invariant d]
      edge_proper := fun d h => vck.edge_proper d (fin4ToColor_inj _ _ h)
    }⟩

/-- Equivalence between `Spec.MapColoring H` (`Spec.Hypermap.FaceColoring H`) and `FaceColoringK H 4`. -/
theorem mapColoring_iff_k4 (H : Spec.Hypermap) :
    Nonempty (Spec.MapColoring H) ↔ Nonempty (FaceColoringK H 4) := by
  constructor
  · rintro ⟨fc⟩
    refine ⟨{
      color := fun d => colorToFin4 (fc.color d)
      face_invariant := fun d => by rw [fc.face_invariant d]
      edge_proper := fun d h => fc.edge_proper d (colorToFin4_inj _ _ h)
    }⟩
  · rintro ⟨fck⟩
    refine ⟨{
      color := fun d => fin4ToColor (fck.color d)
      face_invariant := fun d => by rw [fck.face_invariant d]
      edge_proper := fun d h => fck.edge_proper d (fin4ToColor_inj _ _ h)
    }⟩

/-!
## Pure Arithmetic Pigeonhole Helpers
-/

theorem pigeonhole_4_in_3 (c0 c1 c2 c3 : Nat)
    (_h0 : c0 < 3) (_h1 : c1 < 3) (_h2 : c2 < 3) (_h3 : c3 < 3)
    (_n01 : c1 ≠ c0) (_n02 : c2 ≠ c0) (_n03 : c3 ≠ c0)
    (_n12 : c2 ≠ c1) (_n13 : c3 ≠ c1) (_n23 : c3 ≠ c2) : False := by
  omega

theorem pigeonhole_5_in_4 (c0 c1 c2 c3 c4 : Nat)
    (_h0 : c0 < 4) (_h1 : c1 < 4) (_h2 : c2 < 4) (_h3 : c3 < 4) (_h4 : c4 < 4)
    (_n01 : c1 ≠ c0) (_n02 : c2 ≠ c0) (_n03 : c3 ≠ c0) (_n04 : c4 ≠ c0)
    (_n12 : c2 ≠ c1) (_n13 : c3 ≠ c1) (_n14 : c4 ≠ c1)
    (_n23 : c3 ≠ c2) (_n24 : c4 ≠ c2) (_n34 : c4 ≠ c3) : False := by
  omega

/-!
## 1. Non-Vacuity of Planarity (Existence): Explicit Tetrahedral Hypermap $K_4$
-/

def k4EdgeFun : Fin 12 → Fin 12
  | ⟨0, _⟩ => ⟨3, by decide⟩
  | ⟨1, _⟩ => ⟨6, by decide⟩
  | ⟨2, _⟩ => ⟨9, by decide⟩
  | ⟨3, _⟩ => ⟨0, by decide⟩
  | ⟨4, _⟩ => ⟨11, by decide⟩
  | ⟨5, _⟩ => ⟨7, by decide⟩
  | ⟨6, _⟩ => ⟨1, by decide⟩
  | ⟨7, _⟩ => ⟨5, by decide⟩
  | ⟨8, _⟩ => ⟨10, by decide⟩
  | ⟨9, _⟩ => ⟨2, by decide⟩
  | ⟨10, _⟩ => ⟨8, by decide⟩
  | ⟨11, _⟩ => ⟨4, by decide⟩

def k4NodeFun : Fin 12 → Fin 12
  | ⟨0, _⟩ => ⟨1, by decide⟩
  | ⟨1, _⟩ => ⟨2, by decide⟩
  | ⟨2, _⟩ => ⟨0, by decide⟩
  | ⟨3, _⟩ => ⟨4, by decide⟩
  | ⟨4, _⟩ => ⟨5, by decide⟩
  | ⟨5, _⟩ => ⟨3, by decide⟩
  | ⟨6, _⟩ => ⟨7, by decide⟩
  | ⟨7, _⟩ => ⟨8, by decide⟩
  | ⟨8, _⟩ => ⟨6, by decide⟩
  | ⟨9, _⟩ => ⟨10, by decide⟩
  | ⟨10, _⟩ => ⟨11, by decide⟩
  | ⟨11, _⟩ => ⟨9, by decide⟩

def k4NodeInv : Fin 12 → Fin 12
  | ⟨0, _⟩ => ⟨2, by decide⟩
  | ⟨1, _⟩ => ⟨0, by decide⟩
  | ⟨2, _⟩ => ⟨1, by decide⟩
  | ⟨3, _⟩ => ⟨5, by decide⟩
  | ⟨4, _⟩ => ⟨3, by decide⟩
  | ⟨5, _⟩ => ⟨4, by decide⟩
  | ⟨6, _⟩ => ⟨8, by decide⟩
  | ⟨7, _⟩ => ⟨6, by decide⟩
  | ⟨8, _⟩ => ⟨7, by decide⟩
  | ⟨9, _⟩ => ⟨11, by decide⟩
  | ⟨10, _⟩ => ⟨9, by decide⟩
  | ⟨11, _⟩ => ⟨10, by decide⟩

def k4FaceFun (d : Fin 12) : Fin 12 := k4NodeInv (k4EdgeFun d)
def k4FaceInv (d : Fin 12) : Fin 12 := k4EdgeFun (k4NodeFun d)

theorem k4_edge_inv : ∀ d : Fin 12, k4EdgeFun (k4EdgeFun d) = d := by decide
theorem k4_node_left_inv : ∀ d : Fin 12, k4NodeInv (k4NodeFun d) = d := by decide
theorem k4_node_right_inv : ∀ d : Fin 12, k4NodeFun (k4NodeInv d) = d := by decide
theorem k4_face_left_inv : ∀ d : Fin 12, k4FaceInv (k4FaceFun d) = d := by decide
theorem k4_face_right_inv : ∀ d : Fin 12, k4FaceFun (k4FaceInv d) = d := by decide
theorem k4_enf_id : ∀ d : Fin 12, k4EdgeFun (k4NodeFun (k4FaceFun d)) = d := by decide

abbrev K4_hypermap : Spec.Hypermap where
  Dart := Fin 12
  edge := { f := k4EdgeFun, inv := k4EdgeFun, left_inv := k4_edge_inv, right_inv := k4_edge_inv }
  node := { f := k4NodeFun, inv := k4NodeInv, left_inv := k4_node_left_inv, right_inv := k4_node_right_inv }
  face := { f := k4FaceFun, inv := k4FaceInv, left_inv := k4_face_left_inv, right_inv := k4_face_right_inv }
  edge_involution := k4_edge_inv
  edge_node_face_id := k4_enf_id

instance : DecidableEq K4_hypermap.Dart := inferInstanceAs (DecidableEq (Fin 12))

def K4_darts : List K4_hypermap.Dart :=
  [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩,
   ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩,
   ⟨8, by decide⟩, ⟨9, by decide⟩, ⟨10, by decide⟩, ⟨11, by decide⟩]

/-- Check 1a: `K4_darts` is a complete, duplicate-free dart enumeration for `K4_hypermap`. -/
theorem k4_is_complete_darts : Spec.IsCompleteDarts K4_hypermap K4_darts := by
  refine ⟨by decide, ?_, by decide⟩
  intro (⟨v, hv⟩ : Fin 12)
  match v with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 =>
    simp [K4_darts]
  | _ + 12 => omega

/-- Check 1b (Non-Vacuity of Planarity): `K4_hypermap` satisfies `Spec.IsPlanar` ($V - E + F = 4 - 6 + 4 = 2$). -/
theorem k4_is_planar : Spec.IsPlanar K4_hypermap K4_darts := by
  unfold Spec.IsPlanar
  decide

/-- Check 1c: `K4_hypermap` satisfies `Spec.Hypermap.isBridgeless`. -/
theorem k4_is_bridgeless : Spec.Hypermap.isBridgeless K4_hypermap K4_darts := by
  unfold Spec.Hypermap.isBridgeless
  decide

def k4VertexColor (d : Fin 12) : Spec.Color :=
  if d.val < 3 then Spec.Color.c0
  else if d.val < 6 then Spec.Color.c1
  else if d.val < 9 then Spec.Color.c2
  else Spec.Color.c3

theorem k4_vc_node_inv : ∀ d : Fin 12, k4VertexColor (k4NodeFun d) = k4VertexColor d := by decide
theorem k4_vc_edge_proper : ∀ d : Fin 12, k4VertexColor (k4EdgeFun d) ≠ k4VertexColor d := by decide

/-- Check 1d: `K4_hypermap` admits a valid 4-vertex-coloring and 4-face-coloring (`Spec.MapColoring`). -/
theorem k4_is_4_vertex_colorable : Nonempty (Spec.Hypermap.VertexColoring K4_hypermap) :=
  ⟨{ color := k4VertexColor, node_invariant := k4_vc_node_inv, edge_proper := k4_vc_edge_proper }⟩

def k4FaceColor : Fin 12 → Spec.Color
  | ⟨0, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ => Spec.Color.c0
  | ⟨1, _⟩ | ⟨8, _⟩ | ⟨9, _⟩ => Spec.Color.c1
  | ⟨2, _⟩ | ⟨11, _⟩ | ⟨3, _⟩ => Spec.Color.c2
  | ⟨4, _⟩ | ⟨10, _⟩ | ⟨7, _⟩ => Spec.Color.c3

theorem k4_fc_face_inv : ∀ d : Fin 12, k4FaceColor (k4FaceFun d) = k4FaceColor d := by decide
theorem k4_fc_edge_proper : ∀ d : Fin 12, k4FaceColor (k4EdgeFun d) ≠ k4FaceColor d := by decide

theorem k4_is_4_map_colorable : Nonempty (Spec.MapColoring K4_hypermap) :=
  ⟨{ color := k4FaceColor, face_invariant := k4_fc_face_inv, edge_proper := k4_fc_edge_proper }⟩

/-!
## 2. Non-Triviality of Planarity (Exclusion): Explicit $K_5$ Hypermap & Euler's Bound
-/

def k5EdgeFun : Fin 20 → Fin 20
  | ⟨0, _⟩ => ⟨7, by decide⟩
  | ⟨1, _⟩ => ⟨10, by decide⟩
  | ⟨2, _⟩ => ⟨13, by decide⟩
  | ⟨3, _⟩ => ⟨16, by decide⟩
  | ⟨4, _⟩ => ⟨11, by decide⟩
  | ⟨5, _⟩ => ⟨14, by decide⟩
  | ⟨6, _⟩ => ⟨17, by decide⟩
  | ⟨7, _⟩ => ⟨0, by decide⟩
  | ⟨8, _⟩ => ⟨15, by decide⟩
  | ⟨9, _⟩ => ⟨18, by decide⟩
  | ⟨10, _⟩ => ⟨1, by decide⟩
  | ⟨11, _⟩ => ⟨4, by decide⟩
  | ⟨12, _⟩ => ⟨19, by decide⟩
  | ⟨13, _⟩ => ⟨2, by decide⟩
  | ⟨14, _⟩ => ⟨5, by decide⟩
  | ⟨15, _⟩ => ⟨8, by decide⟩
  | ⟨16, _⟩ => ⟨3, by decide⟩
  | ⟨17, _⟩ => ⟨6, by decide⟩
  | ⟨18, _⟩ => ⟨9, by decide⟩
  | ⟨19, _⟩ => ⟨12, by decide⟩
  | ⟨_ + 20, h⟩ => absurd h (by omega)

def k5NodeFun : Fin 20 → Fin 20
  | ⟨0, _⟩ => ⟨1, by decide⟩
  | ⟨1, _⟩ => ⟨2, by decide⟩
  | ⟨2, _⟩ => ⟨3, by decide⟩
  | ⟨3, _⟩ => ⟨0, by decide⟩
  | ⟨4, _⟩ => ⟨5, by decide⟩
  | ⟨5, _⟩ => ⟨6, by decide⟩
  | ⟨6, _⟩ => ⟨7, by decide⟩
  | ⟨7, _⟩ => ⟨4, by decide⟩
  | ⟨8, _⟩ => ⟨9, by decide⟩
  | ⟨9, _⟩ => ⟨10, by decide⟩
  | ⟨10, _⟩ => ⟨11, by decide⟩
  | ⟨11, _⟩ => ⟨8, by decide⟩
  | ⟨12, _⟩ => ⟨13, by decide⟩
  | ⟨13, _⟩ => ⟨14, by decide⟩
  | ⟨14, _⟩ => ⟨15, by decide⟩
  | ⟨15, _⟩ => ⟨12, by decide⟩
  | ⟨16, _⟩ => ⟨17, by decide⟩
  | ⟨17, _⟩ => ⟨18, by decide⟩
  | ⟨18, _⟩ => ⟨19, by decide⟩
  | ⟨19, _⟩ => ⟨16, by decide⟩
  | ⟨_ + 20, h⟩ => absurd h (by omega)

def k5NodeInv : Fin 20 → Fin 20
  | ⟨0, _⟩ => ⟨3, by decide⟩
  | ⟨1, _⟩ => ⟨0, by decide⟩
  | ⟨2, _⟩ => ⟨1, by decide⟩
  | ⟨3, _⟩ => ⟨2, by decide⟩
  | ⟨4, _⟩ => ⟨7, by decide⟩
  | ⟨5, _⟩ => ⟨4, by decide⟩
  | ⟨6, _⟩ => ⟨5, by decide⟩
  | ⟨7, _⟩ => ⟨6, by decide⟩
  | ⟨8, _⟩ => ⟨11, by decide⟩
  | ⟨9, _⟩ => ⟨8, by decide⟩
  | ⟨10, _⟩ => ⟨9, by decide⟩
  | ⟨11, _⟩ => ⟨10, by decide⟩
  | ⟨12, _⟩ => ⟨15, by decide⟩
  | ⟨13, _⟩ => ⟨12, by decide⟩
  | ⟨14, _⟩ => ⟨13, by decide⟩
  | ⟨15, _⟩ => ⟨14, by decide⟩
  | ⟨16, _⟩ => ⟨19, by decide⟩
  | ⟨17, _⟩ => ⟨16, by decide⟩
  | ⟨18, _⟩ => ⟨17, by decide⟩
  | ⟨19, _⟩ => ⟨18, by decide⟩
  | ⟨_ + 20, h⟩ => absurd h (by omega)

def k5FaceFun (d : Fin 20) : Fin 20 := k5NodeInv (k5EdgeFun d)
def k5FaceInv (d : Fin 20) : Fin 20 := k5EdgeFun (k5NodeFun d)

theorem k5_edge_inv : ∀ d : Fin 20, k5EdgeFun (k5EdgeFun d) = d := by decide
theorem k5_node_left_inv : ∀ d : Fin 20, k5NodeInv (k5NodeFun d) = d := by decide
theorem k5_node_right_inv : ∀ d : Fin 20, k5NodeFun (k5NodeInv d) = d := by decide
theorem k5_face_left_inv : ∀ d : Fin 20, k5FaceInv (k5FaceFun d) = d := by decide
theorem k5_face_right_inv : ∀ d : Fin 20, k5FaceFun (k5FaceInv d) = d := by decide
theorem k5_enf_id : ∀ d : Fin 20, k5EdgeFun (k5NodeFun (k5FaceFun d)) = d := by decide

abbrev K5_hypermap : Spec.Hypermap where
  Dart := Fin 20
  edge := { f := k5EdgeFun, inv := k5EdgeFun, left_inv := k5_edge_inv, right_inv := k5_edge_inv }
  node := { f := k5NodeFun, inv := k5NodeInv, left_inv := k5_node_left_inv, right_inv := k5_node_right_inv }
  face := { f := k5FaceFun, inv := k5FaceInv, left_inv := k5_face_left_inv, right_inv := k5_face_right_inv }
  edge_involution := k5_edge_inv
  edge_node_face_id := k5_enf_id

instance : DecidableEq K5_hypermap.Dart := inferInstanceAs (DecidableEq (Fin 20))

def K5_darts : List K5_hypermap.Dart :=
  [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩,
   ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩,
   ⟨10, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩, ⟨14, by decide⟩,
   ⟨15, by decide⟩, ⟨16, by decide⟩, ⟨17, by decide⟩, ⟨18, by decide⟩, ⟨19, by decide⟩]

theorem k5_is_complete_darts : Spec.IsCompleteDarts K5_hypermap K5_darts := by
  refine ⟨by decide, ?_, by decide⟩
  intro (⟨v, hv⟩ : Fin 20)
  match v with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 =>
    simp [K5_darts]
  | _ + 20 => omega

theorem k5_is_bridgeless : Spec.Hypermap.isBridgeless K5_hypermap K5_darts := by
  unfold Spec.Hypermap.isBridgeless
  decide

/-- Check 2a (Non-Triviality of Planarity): `K5_hypermap` does NOT satisfy `Spec.IsPlanar`. -/
theorem k5_not_planar : ¬ Spec.IsPlanar K5_hypermap K5_darts := by
  unfold Spec.IsPlanar
  decide

/-- Check 2b (Euler's Planar Triangulation Edge Bound):
    Every planar triangulation ($V - E + F = 2$ and $2E = 3F$) satisfies $E \le 3V - 6$. -/
theorem euler_triangulation_edge_bound (V E F : Int)
    (hEuler : V - E + F = 2) (hTriang : 2 * E = 3 * F) :
    E ≤ 3 * V - 6 := by
  omega

/-- Check 2c: $K_5$ ($V = 5, E = 10$) violates Euler's planar triangulation bound since $10 > 3(5) - 6 = 9$. -/
theorem k5_violates_euler_triangulation_bound :
    ¬ (∃ (F : Int), (5 : Int) - 10 + F = 2 ∧ 2 * (10 : Int) = 3 * F) := by
  rintro ⟨F, h1, h2⟩
  omega

/-!
## 3. Sharpness of Coloring (3-Color Counterexample): $K_4$ is NOT 3-Colorable
-/

/-- Check 3a: The planar tetrahedron `K4_hypermap` is NOT 3-vertex-colorable. -/
theorem k4_not_3_vertex_colorable : ¬ Nonempty (VertexColoringK K4_hypermap 3) := by
  rintro ⟨vc⟩
  have h01 : vc.color ⟨1, by decide⟩ = vc.color ⟨0, by decide⟩ := vc.node_invariant ⟨0, by decide⟩
  have h02 : vc.color ⟨2, by decide⟩ = vc.color ⟨0, by decide⟩ :=
    (vc.node_invariant ⟨1, by decide⟩).trans h01
  have h34 : vc.color ⟨4, by decide⟩ = vc.color ⟨3, by decide⟩ := vc.node_invariant ⟨3, by decide⟩
  have h35 : vc.color ⟨5, by decide⟩ = vc.color ⟨3, by decide⟩ :=
    (vc.node_invariant ⟨4, by decide⟩).trans h34
  have h67 : vc.color ⟨7, by decide⟩ = vc.color ⟨6, by decide⟩ := vc.node_invariant ⟨6, by decide⟩
  have h68 : vc.color ⟨8, by decide⟩ = vc.color ⟨6, by decide⟩ :=
    (vc.node_invariant ⟨7, by decide⟩).trans h67
  have h9_10 : vc.color ⟨10, by decide⟩ = vc.color ⟨9, by decide⟩ := vc.node_invariant ⟨9, by decide⟩
  have h9_11 : vc.color ⟨11, by decide⟩ = vc.color ⟨9, by decide⟩ :=
    (vc.node_invariant ⟨10, by decide⟩).trans h9_10
  have e01 : vc.color ⟨3, by decide⟩ ≠ vc.color ⟨0, by decide⟩ := vc.edge_proper ⟨0, by decide⟩
  have e02 : vc.color ⟨6, by decide⟩ ≠ vc.color ⟨0, by decide⟩ := by
    have h := vc.edge_proper ⟨1, by decide⟩
    rwa [h01] at h
  have e03 : vc.color ⟨9, by decide⟩ ≠ vc.color ⟨0, by decide⟩ := by
    have h := vc.edge_proper ⟨2, by decide⟩
    rwa [h02] at h
  have e12 : vc.color ⟨6, by decide⟩ ≠ vc.color ⟨3, by decide⟩ := by
    have h := vc.edge_proper ⟨5, by decide⟩
    change vc.color ⟨7, by decide⟩ ≠ vc.color ⟨5, by decide⟩ at h
    rwa [h67, h35] at h
  have e13 : vc.color ⟨9, by decide⟩ ≠ vc.color ⟨3, by decide⟩ := by
    have h := vc.edge_proper ⟨4, by decide⟩
    change vc.color ⟨11, by decide⟩ ≠ vc.color ⟨4, by decide⟩ at h
    rwa [h9_11, h34] at h
  have e23 : vc.color ⟨9, by decide⟩ ≠ vc.color ⟨6, by decide⟩ := by
    have h := vc.edge_proper ⟨8, by decide⟩
    change vc.color ⟨10, by decide⟩ ≠ vc.color ⟨8, by decide⟩ at h
    rwa [h9_10, h68] at h
  exact pigeonhole_4_in_3
    (vc.color ⟨0, by decide⟩).val (vc.color ⟨3, by decide⟩).val
    (vc.color ⟨6, by decide⟩).val (vc.color ⟨9, by decide⟩).val
    (vc.color ⟨0, by decide⟩).isLt (vc.color ⟨3, by decide⟩).isLt
    (vc.color ⟨6, by decide⟩).isLt (vc.color ⟨9, by decide⟩).isLt
    (fun h => e01 (Fin.ext h)) (fun h => e02 (Fin.ext h)) (fun h => e03 (Fin.ext h))
    (fun h => e12 (Fin.ext h)) (fun h => e13 (Fin.ext h)) (fun h => e23 (Fin.ext h))

/-- Check 3b: The planar tetrahedron `K4_hypermap` is NOT 3-face-colorable. -/
theorem k4_not_3_face_colorable : ¬ Nonempty (FaceColoringK K4_hypermap 3) := by
  rintro ⟨fc⟩
  have f0_5 : fc.color ⟨5, by decide⟩ = fc.color ⟨0, by decide⟩ := fc.face_invariant ⟨0, by decide⟩
  have f0_6 : fc.color ⟨6, by decide⟩ = fc.color ⟨0, by decide⟩ :=
    (fc.face_invariant ⟨5, by decide⟩).trans f0_5
  have f1_8 : fc.color ⟨8, by decide⟩ = fc.color ⟨1, by decide⟩ := fc.face_invariant ⟨1, by decide⟩
  have f1_9 : fc.color ⟨9, by decide⟩ = fc.color ⟨1, by decide⟩ :=
    (fc.face_invariant ⟨8, by decide⟩).trans f1_8
  have f2_11 : fc.color ⟨11, by decide⟩ = fc.color ⟨2, by decide⟩ := fc.face_invariant ⟨2, by decide⟩
  have f2_3 : fc.color ⟨3, by decide⟩ = fc.color ⟨2, by decide⟩ :=
    (fc.face_invariant ⟨11, by decide⟩).trans f2_11
  have f3_10 : fc.color ⟨10, by decide⟩ = fc.color ⟨4, by decide⟩ := fc.face_invariant ⟨4, by decide⟩
  have f3_7 : fc.color ⟨7, by decide⟩ = fc.color ⟨4, by decide⟩ :=
    (fc.face_invariant ⟨10, by decide⟩).trans f3_10
  have e02 : fc.color ⟨2, by decide⟩ ≠ fc.color ⟨0, by decide⟩ := by
    have h := fc.edge_proper ⟨0, by decide⟩
    change fc.color ⟨3, by decide⟩ ≠ fc.color ⟨0, by decide⟩ at h
    rwa [f2_3] at h
  have e01 : fc.color ⟨1, by decide⟩ ≠ fc.color ⟨0, by decide⟩ := by
    have h := fc.edge_proper ⟨6, by decide⟩
    change fc.color ⟨1, by decide⟩ ≠ fc.color ⟨6, by decide⟩ at h
    rwa [f0_6] at h
  have e03 : fc.color ⟨4, by decide⟩ ≠ fc.color ⟨0, by decide⟩ := by
    have h := fc.edge_proper ⟨5, by decide⟩
    change fc.color ⟨7, by decide⟩ ≠ fc.color ⟨5, by decide⟩ at h
    rwa [f3_7, f0_5] at h
  have e12 : fc.color ⟨2, by decide⟩ ≠ fc.color ⟨1, by decide⟩ := by
    have h := fc.edge_proper ⟨9, by decide⟩
    change fc.color ⟨2, by decide⟩ ≠ fc.color ⟨9, by decide⟩ at h
    rwa [f1_9] at h
  have e13 : fc.color ⟨4, by decide⟩ ≠ fc.color ⟨1, by decide⟩ := by
    have h := fc.edge_proper ⟨8, by decide⟩
    change fc.color ⟨10, by decide⟩ ≠ fc.color ⟨8, by decide⟩ at h
    rwa [f3_10, f1_8] at h
  have e23 : fc.color ⟨4, by decide⟩ ≠ fc.color ⟨2, by decide⟩ := by
    have h := fc.edge_proper ⟨11, by decide⟩
    change fc.color ⟨4, by decide⟩ ≠ fc.color ⟨11, by decide⟩ at h
    rwa [f2_11] at h
  exact pigeonhole_4_in_3
    (fc.color ⟨0, by decide⟩).val (fc.color ⟨1, by decide⟩).val
    (fc.color ⟨2, by decide⟩).val (fc.color ⟨4, by decide⟩).val
    (fc.color ⟨0, by decide⟩).isLt (fc.color ⟨1, by decide⟩).isLt
    (fc.color ⟨2, by decide⟩).isLt (fc.color ⟨4, by decide⟩).isLt
    (fun h => e01 (Fin.ext h)) (fun h => e02 (Fin.ext h)) (fun h => e03 (Fin.ext h))
    (fun h => e12 (Fin.ext h)) (fun h => e13 (Fin.ext h)) (fun h => e23 (Fin.ext h))

/-!
## 4. Sharpness of Coloring (4-Color Non-Planar Counterexample): $K_5$ is NOT 4-Colorable
-/

/-- Check 4a: The non-planar hypermap `K5_hypermap` is NOT 4-vertex-colorable (`VertexColoringK K5_hypermap 4`). -/
theorem k5_not_4_vertex_colorable_k : ¬ Nonempty (VertexColoringK K5_hypermap 4) := by
  rintro ⟨vc⟩
  have v0_1 : vc.color ⟨1, by decide⟩ = vc.color ⟨0, by decide⟩ := vc.node_invariant ⟨0, by decide⟩
  have v0_2 : vc.color ⟨2, by decide⟩ = vc.color ⟨0, by decide⟩ := (vc.node_invariant ⟨1, by decide⟩).trans v0_1
  have v0_3 : vc.color ⟨3, by decide⟩ = vc.color ⟨0, by decide⟩ := (vc.node_invariant ⟨2, by decide⟩).trans v0_2
  have v1_5 : vc.color ⟨5, by decide⟩ = vc.color ⟨4, by decide⟩ := vc.node_invariant ⟨4, by decide⟩
  have v1_6 : vc.color ⟨6, by decide⟩ = vc.color ⟨4, by decide⟩ := (vc.node_invariant ⟨5, by decide⟩).trans v1_5
  have v1_7 : vc.color ⟨7, by decide⟩ = vc.color ⟨4, by decide⟩ := (vc.node_invariant ⟨6, by decide⟩).trans v1_6
  have v2_9 : vc.color ⟨9, by decide⟩ = vc.color ⟨8, by decide⟩ := vc.node_invariant ⟨8, by decide⟩
  have v2_10 : vc.color ⟨10, by decide⟩ = vc.color ⟨8, by decide⟩ := (vc.node_invariant ⟨9, by decide⟩).trans v2_9
  have v2_11 : vc.color ⟨11, by decide⟩ = vc.color ⟨8, by decide⟩ := (vc.node_invariant ⟨10, by decide⟩).trans v2_10
  have v3_13 : vc.color ⟨13, by decide⟩ = vc.color ⟨12, by decide⟩ := vc.node_invariant ⟨12, by decide⟩
  have v3_14 : vc.color ⟨14, by decide⟩ = vc.color ⟨12, by decide⟩ := (vc.node_invariant ⟨13, by decide⟩).trans v3_13
  have v3_15 : vc.color ⟨15, by decide⟩ = vc.color ⟨12, by decide⟩ := (vc.node_invariant ⟨14, by decide⟩).trans v3_14
  have v4_17 : vc.color ⟨17, by decide⟩ = vc.color ⟨16, by decide⟩ := vc.node_invariant ⟨16, by decide⟩
  have v4_18 : vc.color ⟨18, by decide⟩ = vc.color ⟨16, by decide⟩ := (vc.node_invariant ⟨17, by decide⟩).trans v4_17
  have v4_19 : vc.color ⟨19, by decide⟩ = vc.color ⟨16, by decide⟩ := (vc.node_invariant ⟨18, by decide⟩).trans v4_18
  have e01 : vc.color ⟨4, by decide⟩ ≠ vc.color ⟨0, by decide⟩ := by
    have h := vc.edge_proper ⟨0, by decide⟩
    change vc.color ⟨7, by decide⟩ ≠ vc.color ⟨0, by decide⟩ at h
    rwa [v1_7] at h
  have e02 : vc.color ⟨8, by decide⟩ ≠ vc.color ⟨0, by decide⟩ := by
    have h := vc.edge_proper ⟨1, by decide⟩
    change vc.color ⟨10, by decide⟩ ≠ vc.color ⟨1, by decide⟩ at h
    rwa [v2_10, v0_1] at h
  have e03 : vc.color ⟨12, by decide⟩ ≠ vc.color ⟨0, by decide⟩ := by
    have h := vc.edge_proper ⟨2, by decide⟩
    change vc.color ⟨13, by decide⟩ ≠ vc.color ⟨2, by decide⟩ at h
    rwa [v3_13, v0_2] at h
  have e04 : vc.color ⟨16, by decide⟩ ≠ vc.color ⟨0, by decide⟩ := by
    have h := vc.edge_proper ⟨3, by decide⟩
    change vc.color ⟨16, by decide⟩ ≠ vc.color ⟨3, by decide⟩ at h
    rwa [v0_3] at h
  have e12 : vc.color ⟨8, by decide⟩ ≠ vc.color ⟨4, by decide⟩ := by
    have h := vc.edge_proper ⟨4, by decide⟩
    change vc.color ⟨11, by decide⟩ ≠ vc.color ⟨4, by decide⟩ at h
    rwa [v2_11] at h
  have e13 : vc.color ⟨12, by decide⟩ ≠ vc.color ⟨4, by decide⟩ := by
    have h := vc.edge_proper ⟨5, by decide⟩
    change vc.color ⟨14, by decide⟩ ≠ vc.color ⟨5, by decide⟩ at h
    rwa [v3_14, v1_5] at h
  have e14 : vc.color ⟨16, by decide⟩ ≠ vc.color ⟨4, by decide⟩ := by
    have h := vc.edge_proper ⟨6, by decide⟩
    change vc.color ⟨17, by decide⟩ ≠ vc.color ⟨6, by decide⟩ at h
    rwa [v4_17, v1_6] at h
  have e23 : vc.color ⟨12, by decide⟩ ≠ vc.color ⟨8, by decide⟩ := by
    have h := vc.edge_proper ⟨8, by decide⟩
    change vc.color ⟨15, by decide⟩ ≠ vc.color ⟨8, by decide⟩ at h
    rwa [v3_15] at h
  have e24 : vc.color ⟨16, by decide⟩ ≠ vc.color ⟨8, by decide⟩ := by
    have h := vc.edge_proper ⟨9, by decide⟩
    change vc.color ⟨18, by decide⟩ ≠ vc.color ⟨9, by decide⟩ at h
    rwa [v4_18, v2_9] at h
  have e34 : vc.color ⟨16, by decide⟩ ≠ vc.color ⟨12, by decide⟩ := by
    have h := vc.edge_proper ⟨12, by decide⟩
    change vc.color ⟨19, by decide⟩ ≠ vc.color ⟨12, by decide⟩ at h
    rwa [v4_19] at h
  exact pigeonhole_5_in_4
    (vc.color ⟨0, by decide⟩).val (vc.color ⟨4, by decide⟩).val
    (vc.color ⟨8, by decide⟩).val (vc.color ⟨12, by decide⟩).val (vc.color ⟨16, by decide⟩).val
    (vc.color ⟨0, by decide⟩).isLt (vc.color ⟨4, by decide⟩).isLt
    (vc.color ⟨8, by decide⟩).isLt (vc.color ⟨12, by decide⟩).isLt (vc.color ⟨16, by decide⟩).isLt
    (fun h => e01 (Fin.ext h)) (fun h => e02 (Fin.ext h)) (fun h => e03 (Fin.ext h)) (fun h => e04 (Fin.ext h))
    (fun h => e12 (Fin.ext h)) (fun h => e13 (Fin.ext h)) (fun h => e14 (Fin.ext h))
    (fun h => e23 (Fin.ext h)) (fun h => e24 (Fin.ext h)) (fun h => e34 (Fin.ext h))

/-- Check 4b: `K5_hypermap` is NOT 4-vertex-colorable under `Spec.Hypermap.VertexColoring`. -/
theorem k5_not_4_vertex_colorable : ¬ Nonempty (Spec.Hypermap.VertexColoring K5_hypermap) := by
  rw [vertexColoring_iff_k4]
  exact k5_not_4_vertex_colorable_k

/-- Check 4c: The dual hypermap `K5_hypermap.dual` is NOT 4-face-colorable under `Spec.MapColoring`. -/
theorem k5_dual_not_4_map_colorable : ¬ Nonempty (Spec.MapColoring K5_hypermap.dual) := by
  rintro ⟨fc⟩
  have hvc : Spec.Hypermap.VertexColoring K5_hypermap := {
    color := fc.color
    node_invariant := fun d => by
      have h := fc.face_invariant (K5_hypermap.node.f d)
      change fc.color (K5_hypermap.node.inv (K5_hypermap.node.f d)) = fc.color (K5_hypermap.node.f d) at h
      rw [K5_hypermap.node.left_inv] at h
      exact h.symm
    edge_proper := fc.edge_proper
  }
  exact k5_not_4_vertex_colorable ⟨hvc⟩

/-!
## 5. Analytic $\mathbb{R}^2$ Dedekind Completeness & Order-Embedding (`Challenge.lean`)
-/

section R2Sanity

theorem r2_rat_ext {p q : Spec.Rat} (hn : p.num = q.num) (hd : p.den = q.den) : p = q := by
  cases p; cases q; cases hn; cases hd; rfl

theorem r2_rat_lt_irrefl (p : Spec.Rat) : ¬ Spec.Rat.lt p p := by
  unfold Spec.Rat.lt; omega

theorem r2_rat_lt_trans {p q r : Spec.Rat}
    (hpq : Spec.Rat.lt p q) (hqr : Spec.Rat.lt q r) : Spec.Rat.lt p r := by
  unfold Spec.Rat.lt at hpq hqr ⊢
  have hqden : (0 : Int) < Int.ofNat q.den := Int.natCast_pos.mpr q.den_pos
  have hpden : (0 : Int) < Int.ofNat p.den := Int.natCast_pos.mpr p.den_pos
  have hrden : (0 : Int) < Int.ofNat r.den := Int.natCast_pos.mpr r.den_pos
  have h1 := Int.mul_lt_mul_of_pos_right hpq hrden
  have h2 := Int.mul_lt_mul_of_pos_right hqr hpden
  have h3 : (p.num * Int.ofNat r.den) * Int.ofNat q.den < (r.num * Int.ofNat p.den) * Int.ofNat q.den := by
    have ha : q.num * Int.ofNat p.den * Int.ofNat r.den = q.num * Int.ofNat r.den * Int.ofNat p.den := by
      rw [Int.mul_assoc, Int.mul_comm (Int.ofNat p.den), ← Int.mul_assoc]
    have hl : (p.num * Int.ofNat r.den) * Int.ofNat q.den = p.num * Int.ofNat q.den * Int.ofNat r.den := by
      rw [Int.mul_assoc, Int.mul_comm (Int.ofNat r.den), ← Int.mul_assoc]
    have hr : (r.num * Int.ofNat p.den) * Int.ofNat q.den = r.num * Int.ofNat q.den * Int.ofNat p.den := by
      rw [Int.mul_assoc, Int.mul_comm (Int.ofNat p.den), ← Int.mul_assoc]
    omega
  exact Int.lt_of_mul_lt_mul_right h3 (Int.le_of_lt hqden)

theorem r2_rat_lt_asymm {p q : Spec.Rat} (h : Spec.Rat.lt p q) : ¬ Spec.Rat.lt q p := by
  unfold Spec.Rat.lt at h ⊢; omega

theorem r2_rat_eq_of_cross {p q : Spec.Rat}
    (h : p.num * Int.ofNat q.den = q.num * Int.ofNat p.den) : p = q := by
  have hnat : p.num.natAbs * q.den = q.num.natAbs * p.den := by
    have ha := congrArg Int.natAbs h
    simp only [Int.natAbs_mul] at ha
    exact ha
  have hpdvd : p.den ∣ q.den := by
    have hc : Nat.Coprime p.den p.num.natAbs := by
      change Nat.gcd p.den p.num.natAbs = 1; rw [Nat.gcd_comm]; exact p.reduced
    exact hc.dvd_of_dvd_mul_right ⟨q.num.natAbs, by
      have h1 : q.den * p.num.natAbs = p.num.natAbs * q.den := Nat.mul_comm _ _
      have h2 : q.num.natAbs * p.den = p.den * q.num.natAbs := Nat.mul_comm _ _
      calc q.den * p.num.natAbs = p.num.natAbs * q.den := h1
        _ = q.num.natAbs * p.den := hnat
        _ = p.den * q.num.natAbs := h2⟩
  have hqdvd : q.den ∣ p.den := by
    have hc : Nat.Coprime q.den q.num.natAbs := by
      change Nat.gcd q.den q.num.natAbs = 1; rw [Nat.gcd_comm]; exact q.reduced
    exact hc.dvd_of_dvd_mul_right ⟨p.num.natAbs, by
      have h1 : p.den * q.num.natAbs = q.num.natAbs * p.den := Nat.mul_comm _ _
      have h2 : p.num.natAbs * q.den = q.den * p.num.natAbs := Nat.mul_comm _ _
      calc p.den * q.num.natAbs = q.num.natAbs * p.den := h1
        _ = p.num.natAbs * q.den := hnat.symm
        _ = q.den * p.num.natAbs := h2⟩
  have hdeq : p.den = q.den := Nat.dvd_antisymm hpdvd hqdvd
  have hnum : p.num = q.num := by
    rw [hdeq] at h
    exact Int.eq_of_mul_eq_mul_right (Int.ne_of_gt (Int.natCast_pos.mpr q.den_pos)) h
  exact r2_rat_ext hnum hdeq

theorem r2_rat_lt_trichotomy (p q : Spec.Rat) : Spec.Rat.lt p q ∨ p = q ∨ Spec.Rat.lt q p := by
  unfold Spec.Rat.lt
  have h : p.num * Int.ofNat q.den < q.num * Int.ofNat p.den ∨
           p.num * Int.ofNat q.den = q.num * Int.ofNat p.den ∨
           q.num * Int.ofNat p.den < p.num * Int.ofNat q.den := by omega
  rcases h with hlt | heq | hgt
  · exact Or.inl hlt
  · exact Or.inr (Or.inl (r2_rat_eq_of_cross heq))
  · exact Or.inr (Or.inr hgt)

def r2RatMkNorm (n : Int) (d : Nat) (hd : 0 < d) : Spec.Rat :=
  let g := Nat.gcd n.natAbs d
  have hg : 0 < g := Nat.gcd_pos_of_pos_right n.natAbs hd
  have hgd : g ∣ d := Nat.gcd_dvd_right n.natAbs d
  have hgn : g ∣ n.natAbs := Nat.gcd_dvd_left n.natAbs d
  have hgn_int : (g : Int) ∣ n := Int.ofNat_dvd_left.mpr hgn
  { num := n / (g : Int)
    den := d / g
    den_pos := Nat.div_pos (Nat.le_of_dvd hd hgd) hg
    reduced := by
      have hdiv : (n / (g : Int)).natAbs = n.natAbs / g := by
        rw [Int.natAbs_ediv, Int.natAbs_natCast]
        have h : 0 ≤ n ∨ (g : Int) = 0 ∨ (g : Int) ∣ n := Or.inr (Or.inr hgn_int)
        simp only [h, ↓reduceIte, Nat.add_zero]
      rw [hdiv, Nat.gcd_div hgn hgd, Nat.div_self hg] }

theorem r2_rat_mkNorm_cross (n : Int) (d : Nat) (hd : 0 < d) :
    (r2RatMkNorm n d hd).num * Int.ofNat d = n * Int.ofNat (r2RatMkNorm n d hd).den := by
  let g := Nat.gcd n.natAbs d
  have hgd : g ∣ d := Nat.gcd_dvd_right n.natAbs d
  have hgn_int : (g : Int) ∣ n := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left n.natAbs d)
  have hnum : (r2RatMkNorm n d hd).num * (g : Int) = n := Int.ediv_mul_cancel hgn_int
  have hden : (r2RatMkNorm n d hd).den * g = d := Nat.div_mul_cancel hgd
  have hden_int : Int.ofNat (r2RatMkNorm n d hd).den * (g : Int) = Int.ofNat d := by
    have hmul := Int.natCast_mul (r2RatMkNorm n d hd).den g
    change Int.ofNat ((r2RatMkNorm n d hd).den * g) = Int.ofNat (r2RatMkNorm n d hd).den * (g : Int) at hmul
    rw [hden] at hmul; exact hmul.symm
  calc (r2RatMkNorm n d hd).num * Int.ofNat d
      = (r2RatMkNorm n d hd).num * (Int.ofNat (r2RatMkNorm n d hd).den * (g : Int)) := by rw [← hden_int]
    _ = ((r2RatMkNorm n d hd).num * (g : Int)) * Int.ofNat (r2RatMkNorm n d hd).den := by
        rw [Int.mul_assoc, Int.mul_comm (Int.ofNat (r2RatMkNorm n d hd).den), ← Int.mul_assoc]
    _ = n * Int.ofNat (r2RatMkNorm n d hd).den := by rw [hnum]

theorem r2_rat_lt_mkNorm_iff (p : Spec.Rat) (n : Int) (d : Nat) (hd : 0 < d) :
    Spec.Rat.lt p (r2RatMkNorm n d hd) ↔ p.num * Int.ofNat d < n * Int.ofNat p.den := by
  unfold Spec.Rat.lt
  let q := r2RatMkNorm n d hd
  have hd_pos : (0 : Int) < Int.ofNat d := Int.natCast_pos.mpr hd
  have hq_pos : (0 : Int) < Int.ofNat q.den := Int.natCast_pos.mpr q.den_pos
  have hcross : q.num * Int.ofNat d = n * Int.ofNat q.den := r2_rat_mkNorm_cross n d hd
  constructor
  · intro h
    have hmul := Int.mul_lt_mul_of_pos_right h hd_pos
    have hr : q.num * Int.ofNat p.den * Int.ofNat d = n * Int.ofNat p.den * Int.ofNat q.den := by
      rw [Int.mul_assoc, Int.mul_comm (Int.ofNat p.den) (Int.ofNat d), ← Int.mul_assoc, hcross,
          Int.mul_assoc, Int.mul_comm (Int.ofNat q.den), ← Int.mul_assoc]
    have hl : p.num * Int.ofNat d * Int.ofNat q.den = p.num * Int.ofNat q.den * Int.ofNat d := by
      rw [Int.mul_assoc, Int.mul_comm (Int.ofNat d), ← Int.mul_assoc]
    rw [hr, ← hl] at hmul; exact Int.lt_of_mul_lt_mul_right hmul (Int.le_of_lt hq_pos)
  · intro h
    have hmul := Int.mul_lt_mul_of_pos_right h hq_pos
    have hr : n * Int.ofNat p.den * Int.ofNat q.den = q.num * Int.ofNat p.den * Int.ofNat d := by
      rw [Int.mul_assoc, Int.mul_comm (Int.ofNat p.den) (Int.ofNat q.den), ← Int.mul_assoc, ← hcross,
          Int.mul_assoc, Int.mul_comm (Int.ofNat d), ← Int.mul_assoc]
    have hl : p.num * Int.ofNat q.den * Int.ofNat d = p.num * Int.ofNat d * Int.ofNat q.den := by
      rw [Int.mul_assoc, Int.mul_comm (Int.ofNat q.den), ← Int.mul_assoc]
    rw [hr, ← hl] at hmul; exact Int.lt_of_mul_lt_mul_right hmul (Int.le_of_lt hd_pos)

theorem r2_rat_mkNorm_lt_iff (n : Int) (d : Nat) (hd : 0 < d) (q : Spec.Rat) :
    Spec.Rat.lt (r2RatMkNorm n d hd) q ↔ n * Int.ofNat q.den < q.num * Int.ofNat d := by
  unfold Spec.Rat.lt
  let p := r2RatMkNorm n d hd
  have hp_pos : (0 : Int) < Int.ofNat p.den := Int.natCast_pos.mpr p.den_pos
  have hd_pos : (0 : Int) < Int.ofNat d := Int.natCast_pos.mpr hd
  have hcross : p.num * Int.ofNat d = n * Int.ofNat p.den := r2_rat_mkNorm_cross n d hd
  constructor
  · intro h
    have hmul := Int.mul_lt_mul_of_pos_right h hd_pos
    have hl : p.num * Int.ofNat q.den * Int.ofNat d = n * Int.ofNat q.den * Int.ofNat p.den := by
      rw [Int.mul_assoc, Int.mul_comm (Int.ofNat q.den) (Int.ofNat d), ← Int.mul_assoc, hcross,
          Int.mul_assoc, Int.mul_comm (Int.ofNat p.den), ← Int.mul_assoc]
    have hr : q.num * Int.ofNat d * Int.ofNat p.den = q.num * Int.ofNat p.den * Int.ofNat d := by
      rw [Int.mul_assoc, Int.mul_comm (Int.ofNat d), ← Int.mul_assoc]
    rw [hl, ← hr] at hmul; exact Int.lt_of_mul_lt_mul_right hmul (Int.le_of_lt hp_pos)
  · intro h
    have hmul := Int.mul_lt_mul_of_pos_right h hp_pos
    have hl : n * Int.ofNat q.den * Int.ofNat p.den = p.num * Int.ofNat q.den * Int.ofNat d := by
      rw [Int.mul_assoc, Int.mul_comm (Int.ofNat q.den) (Int.ofNat p.den), ← Int.mul_assoc, ← hcross,
          Int.mul_assoc, Int.mul_comm (Int.ofNat d), ← Int.mul_assoc]
    have hr : q.num * Int.ofNat p.den * Int.ofNat d = q.num * Int.ofNat d * Int.ofNat p.den := by
      rw [Int.mul_assoc, Int.mul_comm (Int.ofNat p.den), ← Int.mul_assoc]
    rw [hl, ← hr] at hmul; exact Int.lt_of_mul_lt_mul_right hmul (Int.le_of_lt hd_pos)

def r2RatMid (p q : Spec.Rat) : Spec.Rat :=
  r2RatMkNorm (p.num * Int.ofNat q.den + q.num * Int.ofNat p.den) (2 * (p.den * q.den))
    (Nat.mul_pos (by decide) (Nat.mul_pos p.den_pos q.den_pos))

theorem r2_rat_lt_mid_left {p q : Spec.Rat} (h : Spec.Rat.lt p q) :
    Spec.Rat.lt p (r2RatMid p q) := by
  unfold Spec.Rat.lt at h; unfold r2RatMid; rw [r2_rat_lt_mkNorm_iff]
  have hpden : (0 : Int) < Int.ofNat p.den := Int.natCast_pos.mpr p.den_pos
  have hmul := Int.mul_lt_mul_of_pos_right h hpden
  have hden : Int.ofNat (2 * (p.den * q.den)) = 2 * (Int.ofNat p.den * Int.ofNat q.den) := by
    change ((2 * (p.den * q.den) : Nat) : Int) = 2 * ((p.den : Int) * (q.den : Int))
    rw [Int.natCast_mul, Int.natCast_mul]; rfl
  rw [hden]
  have hcomm : p.num * (2 * (Int.ofNat p.den * Int.ofNat q.den)) =
      2 * (p.num * Int.ofNat q.den * Int.ofNat p.den) := by
    calc p.num * (2 * (Int.ofNat p.den * Int.ofNat q.den))
        = (p.num * 2) * (Int.ofNat p.den * Int.ofNat q.den) := by rw [Int.mul_assoc]
      _ = (2 * p.num) * (Int.ofNat q.den * Int.ofNat p.den) := by rw [Int.mul_comm p.num 2, Int.mul_comm (Int.ofNat p.den)]
      _ = 2 * (p.num * (Int.ofNat q.den * Int.ofNat p.den)) := by rw [Int.mul_assoc]
      _ = 2 * (p.num * Int.ofNat q.den * Int.ofNat p.den) := by rw [Int.mul_assoc p.num]
  have hr : (p.num * Int.ofNat q.den + q.num * Int.ofNat p.den) * Int.ofNat p.den =
      p.num * Int.ofNat q.den * Int.ofNat p.den + q.num * Int.ofNat p.den * Int.ofNat p.den :=
    Int.add_mul _ _ _
  omega

theorem r2_rat_mid_lt_right {p q : Spec.Rat} (h : Spec.Rat.lt p q) :
    Spec.Rat.lt (r2RatMid p q) q := by
  unfold Spec.Rat.lt at h; unfold r2RatMid; rw [r2_rat_mkNorm_lt_iff]
  have hqden : (0 : Int) < Int.ofNat q.den := Int.natCast_pos.mpr q.den_pos
  have hmul := Int.mul_lt_mul_of_pos_right h hqden
  have hden : Int.ofNat (2 * (p.den * q.den)) = 2 * (Int.ofNat p.den * Int.ofNat q.den) := by
    change ((2 * (p.den * q.den) : Nat) : Int) = 2 * ((p.den : Int) * (q.den : Int))
    rw [Int.natCast_mul, Int.natCast_mul]; rfl
  rw [hden]
  have hcomm : q.num * (2 * (Int.ofNat p.den * Int.ofNat q.den)) =
      2 * (q.num * Int.ofNat p.den * Int.ofNat q.den) := by
    calc q.num * (2 * (Int.ofNat p.den * Int.ofNat q.den))
        = (q.num * 2) * (Int.ofNat p.den * Int.ofNat q.den) := by rw [Int.mul_assoc]
      _ = (2 * q.num) * (Int.ofNat p.den * Int.ofNat q.den) := by rw [Int.mul_comm q.num 2]
      _ = 2 * (q.num * (Int.ofNat p.den * Int.ofNat q.den)) := by rw [Int.mul_assoc]
      _ = 2 * (q.num * Int.ofNat p.den * Int.ofNat q.den) := by rw [Int.mul_assoc q.num]
  have hl : (p.num * Int.ofNat q.den + q.num * Int.ofNat p.den) * Int.ofNat q.den =
      p.num * Int.ofNat q.den * Int.ofNat q.den + q.num * Int.ofNat p.den * Int.ofNat q.den :=
    Int.add_mul _ _ _
  omega

theorem r2_rat_exists_lt (p : Spec.Rat) : ∃ r : Spec.Rat, Spec.Rat.lt r p := by
  refine ⟨r2RatMkNorm (p.num - 1) p.den p.den_pos, ?_⟩
  rw [r2_rat_mkNorm_lt_iff]
  exact Int.mul_lt_mul_of_pos_right (by omega) (Int.natCast_pos.mpr p.den_pos)

theorem r2_rat_exists_gt (p : Spec.Rat) : ∃ r : Spec.Rat, Spec.Rat.lt p r := by
  refine ⟨r2RatMkNorm (p.num + 1) p.den p.den_pos, ?_⟩
  rw [r2_rat_lt_mkNorm_iff]
  exact Int.mul_lt_mul_of_pos_right (by omega) (Int.natCast_pos.mpr p.den_pos)

def r2RealLe (x y : Spec.Real) : Prop := ∀ q : Spec.Rat, x.cut q → y.cut q

theorem r2_real_lt_irrefl (x : Spec.Real) : ¬ Spec.Real.lt x x := by
  rintro ⟨q, h1, h2⟩; exact h2 h1

theorem r2_real_lt_trans {x y z : Spec.Real}
    (hxy : Spec.Real.lt x y) (hyz : Spec.Real.lt y z) : Spec.Real.lt x z := by
  rcases hxy with ⟨q, hqy, hqx⟩; rcases hyz with ⟨r, hrz, hry⟩
  rcases r2_rat_lt_trichotomy q r with hqr | rfl | hrq
  · exact ⟨r, hrz, fun hrx => hqx (x.lower r q hqr hrx)⟩
  · exact absurd hqy hry
  · exact absurd (y.lower q r hrq hqy) hry

theorem r2_real_lt_asymm {x y : Spec.Real} (h : Spec.Real.lt x y) : ¬ Spec.Real.lt y x :=
  fun h2 => r2_real_lt_irrefl x (r2_real_lt_trans h h2)

theorem r2_real_le_iff_not_lt {x y : Spec.Real} : r2RealLe x y ↔ ¬ Spec.Real.lt y x := by
  constructor
  · intro hle ⟨q, hqx, hqy⟩; exact hqy (hle q hqx)
  · intro hnlt q hqx; exact Classical.byContradiction fun hqy => hnlt ⟨q, hqx, hqy⟩

theorem r2_real_lt_or_ge (x y : Spec.Real) : Spec.Real.lt x y ∨ r2RealLe y x := by
  rw [r2_real_le_iff_not_lt]; exact Classical.em _

theorem r2_real_le_of_lt {x y : Spec.Real} (h : Spec.Real.lt x y) : r2RealLe x y :=
  r2_real_le_iff_not_lt.mpr (r2_real_lt_asymm h)

theorem r2_real_le_trans {x y z : Spec.Real} (h1 : r2RealLe x y) (h2 : r2RealLe y z) : r2RealLe x z :=
  fun q h => h2 q (h1 q h)

theorem r2_real_lt_of_le_of_lt {x y z : Spec.Real} (h1 : r2RealLe x y) (h2 : Spec.Real.lt y z) :
    Spec.Real.lt x z := by
  rcases h2 with ⟨q, hqz, hqy⟩; exact ⟨q, hqz, fun hqx => hqy (h1 q hqx)⟩

theorem r2_real_lt_of_lt_of_le {x y z : Spec.Real} (h1 : Spec.Real.lt x y) (h2 : r2RealLe y z) :
    Spec.Real.lt x z := by
  rcases h1 with ⟨q, hqy, hqx⟩; exact ⟨q, h2 q hqy, hqx⟩

def r2OfRat (r : Spec.Rat) : Spec.Real where
  cut := fun q => Spec.Rat.lt q r
  nonempty := r2_rat_exists_lt r
  bounded := ⟨r, fun _ h => h⟩
  lower := fun _ _ h1 h2 => r2_rat_lt_trans h1 h2
  isOpen := fun q hq => ⟨r2RatMid q r, r2_rat_lt_mid_left hq, r2_rat_mid_lt_right hq⟩

theorem r2_ofRat_lt_real_iff (q : Spec.Rat) (x : Spec.Real) :
    Spec.Real.lt (r2OfRat q) x ↔ x.cut q := by
  constructor
  · rintro ⟨r, hrx, hrq⟩
    rcases r2_rat_lt_trichotomy q r with hqr | rfl | hrq'
    · exact x.lower r q hqr hrx
    · exact hrx
    · exact absurd hrq' hrq
  · intro hxq
    rcases x.isOpen q hxq with ⟨r, hqr, hrx⟩
    exact ⟨r, hrx, fun hrq => r2_rat_lt_asymm hqr hrq⟩

/-- **Check 5a (`ofRat_lt_iff`):** `r2OfRat` embeds `Spec.Rat` into `Spec.Real` order-isomorphically. -/
theorem r2_ofRat_lt_iff (p q : Spec.Rat) :
    Spec.Real.lt (r2OfRat p) (r2OfRat q) ↔ Spec.Rat.lt p q := by
  rw [r2_ofRat_lt_real_iff]; rfl

theorem r2_exists_rat_between {x y : Spec.Real} (hxy : Spec.Real.lt x y) :
    ∃ q : Spec.Rat, Spec.Real.lt x (r2OfRat q) ∧ Spec.Real.lt (r2OfRat q) y := by
  rcases hxy with ⟨q1, hqy1, hqx1⟩
  rcases y.isOpen q1 hqy1 with ⟨q2, hq12, hqy2⟩
  exact ⟨q2, ⟨q1, hq12, hqx1⟩, (r2_ofRat_lt_real_iff q2 y).mpr hqy2⟩

theorem r2_real_exists_lt (x : Spec.Real) : ∃ y : Spec.Real, Spec.Real.lt y x := by
  rcases x.nonempty with ⟨q, hq⟩; exact ⟨r2OfRat q, (r2_ofRat_lt_real_iff q x).mpr hq⟩

theorem r2_real_exists_gt (x : Spec.Real) : ∃ y : Spec.Real, Spec.Real.lt x y := by
  rcases x.bounded with ⟨u, hu⟩
  rcases r2_rat_exists_gt u with ⟨v, huv⟩
  exact ⟨r2OfRat v, u, huv, fun hxu => r2_rat_lt_irrefl u (hu u hxu)⟩

def r2RealMin (x y : Spec.Real) : Spec.Real where
  cut := fun q => x.cut q ∧ y.cut q
  nonempty := by
    rcases x.nonempty with ⟨a, ha⟩; rcases y.nonempty with ⟨b, hb⟩
    rcases r2_rat_lt_trichotomy a b with hab | rfl | hba
    · exact ⟨a, ha, y.lower b a hab hb⟩
    · exact ⟨a, ha, hb⟩
    · exact ⟨b, x.lower a b hba ha, hb⟩
  bounded := by rcases x.bounded with ⟨u, hu⟩; exact ⟨u, fun q hq => hu q hq.1⟩
  lower := fun q r hrq ⟨hx, hy⟩ => ⟨x.lower q r hrq hx, y.lower q r hrq hy⟩
  isOpen := fun q ⟨hx, hy⟩ => by
    rcases x.isOpen q hx with ⟨r1, h1, hr1⟩; rcases y.isOpen q hy with ⟨r2, h2, hr2⟩
    rcases r2_rat_lt_trichotomy r1 r2 with h12 | rfl | h21
    · exact ⟨r1, h1, hr1, y.lower r2 r1 h12 hr2⟩
    · exact ⟨r1, h1, hr1, hr2⟩
    · exact ⟨r2, h2, x.lower r1 r2 h21 hr1, hr2⟩

theorem r2_real_min_le_left (x y : Spec.Real) : r2RealLe (r2RealMin x y) x := fun _ h => h.1
theorem r2_real_min_le_right (x y : Spec.Real) : r2RealLe (r2RealMin x y) y := fun _ h => h.2
theorem r2_real_lt_min {z x y : Spec.Real} (hx : Spec.Real.lt z x) (hy : Spec.Real.lt z y) :
    Spec.Real.lt z (r2RealMin x y) := by
  rcases hx with ⟨a, hax, haz⟩; rcases hy with ⟨b, hby, hbz⟩
  rcases r2_rat_lt_trichotomy a b with hab | rfl | hba
  · exact ⟨a, ⟨hax, y.lower b a hab hby⟩, haz⟩
  · exact ⟨a, ⟨hax, hby⟩, haz⟩
  · exact ⟨b, ⟨x.lower a b hba hax, hby⟩, hbz⟩

def r2RealMax (x y : Spec.Real) : Spec.Real where
  cut := fun q => x.cut q ∨ y.cut q
  nonempty := by rcases x.nonempty with ⟨q, hq⟩; exact ⟨q, Or.inl hq⟩
  bounded := by
    rcases x.bounded with ⟨u1, hu1⟩; rcases y.bounded with ⟨u2, hu2⟩
    rcases r2_rat_lt_trichotomy u1 u2 with h12 | rfl | h21
    · exact ⟨u2, fun q hq => hq.elim (fun hx => r2_rat_lt_trans (hu1 q hx) h12) (hu2 q)⟩
    · exact ⟨u1, fun q hq => hq.elim (hu1 q) (hu2 q)⟩
    · exact ⟨u1, fun q hq => hq.elim (hu1 q) (fun hy => r2_rat_lt_trans (hu2 q hy) h21)⟩
  lower := fun q r hrq hq => hq.elim (fun hx => Or.inl (x.lower q r hrq hx)) (fun hy => Or.inr (y.lower q r hrq hy))
  isOpen := fun q hq => hq.elim
    (fun hx => by rcases x.isOpen q hx with ⟨r, hr, hrx⟩; exact ⟨r, hr, Or.inl hrx⟩)
    (fun hy => by rcases y.isOpen q hy with ⟨r, hr, hry⟩; exact ⟨r, hr, Or.inr hry⟩)

theorem r2_real_le_max_left (x y : Spec.Real) : r2RealLe x (r2RealMax x y) := fun _ h => Or.inl h
theorem r2_real_le_max_right (x y : Spec.Real) : r2RealLe y (r2RealMax x y) := fun _ h => Or.inr h
theorem r2_real_max_lt {x y z : Spec.Real} (hx : Spec.Real.lt x z) (hy : Spec.Real.lt y z) :
    Spec.Real.lt (r2RealMax x y) z := by
  rcases hx with ⟨a, haz, hax⟩; rcases hy with ⟨b, hbz, hby⟩
  rcases r2_rat_lt_trichotomy a b with hab | rfl | hba
  · exact ⟨b, hbz, fun h => h.elim (fun ha => hax (x.lower b a hab ha)) hby⟩
  · exact ⟨a, haz, fun h => h.elim hax hby⟩
  · exact ⟨a, haz, fun h => h.elim hax (fun hb => hby (y.lower a b hba hb))⟩

def r2RealSup (S : Spec.Real → Prop) (hne : ∃ x, S x) (hbdd : ∃ u, ∀ x, S x → r2RealLe x u) :
    Spec.Real where
  cut := fun q => ∃ x, S x ∧ x.cut q
  nonempty := by rcases hne with ⟨x, hx⟩; rcases x.nonempty with ⟨q, hq⟩; exact ⟨q, x, hx, hq⟩
  bounded := by
    rcases hbdd with ⟨u, hu⟩; rcases u.bounded with ⟨b, hb⟩
    exact ⟨b, fun q ⟨x, hx, hqx⟩ => hb q (hu x hx q hqx)⟩
  lower := fun q r hrq ⟨x, hx, hqx⟩ => ⟨x, hx, x.lower q r hrq hqx⟩
  isOpen := fun q ⟨x, hx, hqx⟩ => by rcases x.isOpen q hqx with ⟨r, hr, hrx⟩; exact ⟨r, hr, x, hx, hrx⟩

/-- **Check 5b (`real_has_sup`):** Dedekind completeness (Least Upper Bound property) of `Spec.Real`. -/
theorem r2_real_has_sup (S : Spec.Real → Prop) (hne : ∃ x, S x)
    (hbdd : ∃ u, ∀ x, S x → r2RealLe x u) :
    ∃ s : Spec.Real, (∀ x, S x → r2RealLe x s) ∧ (∀ u, (∀ x, S x → r2RealLe x u) → r2RealLe s u) :=
  ⟨r2RealSup S hne hbdd, fun x hx _ hqx => ⟨x, hx, hqx⟩, fun _ hu _ ⟨x, hx, hqx⟩ => hu x hx _ hqx⟩

theorem r2_openRect_isOpen (x1 x2 y1 y2 : Spec.Real) :
    Spec.IsOpen (Spec.OpenRect x1 x2 y1 y2) :=
  fun _ hz => ⟨x1, x2, y1, y2, hz, fun _ hw => hw⟩

theorem r2_isOpen_union {r1 r2 : Spec.Region} (h1 : Spec.IsOpen r1) (h2 : Spec.IsOpen r2) :
    Spec.IsOpen (fun z => r1 z ∨ r2 z) := by
  intro z hz
  rcases hz with hz1 | hz2
  · rcases h1 z hz1 with ⟨a, b, c, d, hrect, hsub⟩
    exact ⟨a, b, c, d, hrect, fun w hw => Or.inl (hsub w hw)⟩
  · rcases h2 z hz2 with ⟨a, b, c, d, hrect, hsub⟩
    exact ⟨a, b, c, d, hrect, fun w hw => Or.inr (hsub w hw)⟩

theorem r2_not_closure_of_openRect {r : Spec.Region} {x1 x2 y1 y2 : Spec.Real} {z : Spec.Point}
    (hz : Spec.OpenRect x1 x2 y1 y2 z) (hdisj : ∀ w, Spec.OpenRect x1 x2 y1 y2 w → ¬ r w) :
    ¬ Spec.Closure r z := by
  intro hcl
  rcases hcl (Spec.OpenRect x1 x2 y1 y2) (r2_openRect_isOpen x1 x2 y1 y2) hz with ⟨w, hw, hr⟩
  exact hdisj w hw hr

theorem r2_closure_openRect_of_le {x1 x2 y1 y2 px py : Spec.Real}
    (hx12 : Spec.Real.lt x1 x2) (hy12 : Spec.Real.lt y1 y2)
    (hx1 : r2RealLe x1 px) (hx2 : r2RealLe px x2)
    (hy1 : r2RealLe y1 py) (hy2 : r2RealLe py y2) :
    Spec.Closure (Spec.OpenRect x1 x2 y1 y2) (px, py) := by
  intro u hu hup
  rcases hu (px, py) hup with ⟨a1, a2, b1, b2, ⟨ha1, ha2, hb1, hb2⟩, hsub⟩
  have hloX : Spec.Real.lt (r2RealMax a1 x1) (r2RealMin a2 x2) := by
    apply r2_real_max_lt
    · exact r2_real_lt_min (r2_real_lt_trans ha1 ha2) (r2_real_lt_of_lt_of_le ha1 hx2)
    · exact r2_real_lt_min (r2_real_lt_of_le_of_lt hx1 ha2) hx12
  have hloY : Spec.Real.lt (r2RealMax b1 y1) (r2RealMin b2 y2) := by
    apply r2_real_max_lt
    · exact r2_real_lt_min (r2_real_lt_trans hb1 hb2) (r2_real_lt_of_lt_of_le hb1 hy2)
    · exact r2_real_lt_min (r2_real_lt_of_le_of_lt hy1 hb2) hy12
  rcases r2_exists_rat_between hloX with ⟨qx, hqx1, hqx2⟩
  rcases r2_exists_rat_between hloY with ⟨qy, hqy1, hqy2⟩
  refine ⟨(r2OfRat qx, r2OfRat qy), hsub _ ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · exact r2_real_lt_of_le_of_lt (r2_real_le_max_left a1 x1) hqx1
  · exact r2_real_lt_of_lt_of_le hqx2 (r2_real_min_le_left a2 x2)
  · exact r2_real_lt_of_le_of_lt (r2_real_le_max_left b1 y1) hqy1
  · exact r2_real_lt_of_lt_of_le hqy2 (r2_real_min_le_left b2 y2)
  · exact r2_real_lt_of_le_of_lt (r2_real_le_max_right a1 x1) hqx1
  · exact r2_real_lt_of_lt_of_le hqx2 (r2_real_min_le_right a2 x2)
  · exact r2_real_lt_of_le_of_lt (r2_real_le_max_right b1 y1) hqy1
  · exact r2_real_lt_of_lt_of_le hqy2 (r2_real_min_le_right b2 y2)

theorem r2_horiz_segment_connected {px qx py : Spec.Real} (hpq : r2RealLe px qx)
    {u v : Spec.Region} (hu : Spec.IsOpen u) (hv : Spec.IsOpen v)
    (hcov : ∀ t, r2RealLe px t → r2RealLe t qx → u (t, py) ∨ v (t, py))
    (hup : u (px, py)) (hvq : v (qx, py)) :
    ∃ x, r2RealLe px x ∧ r2RealLe x qx ∧ u (x, py) ∧ v (x, py) := by
  let S : Spec.Real → Prop := fun x => r2RealLe px x ∧ r2RealLe x qx ∧ ∀ t, r2RealLe px t → r2RealLe t x → u (t, py)
  have hpx_S : S px := ⟨fun _ h => h, hpq, fun t h1 h2 => by
    have heq : t = px := by
      have hcut : t.cut = px.cut := funext fun r => propext ⟨h2 r, h1 r⟩
      cases t; cases px; cases hcut; rfl
    simpa [heq] using hup⟩
  have hS_ne : ∃ x, S x := ⟨px, hpx_S⟩
  have hS_bdd : ∃ b, ∀ x, S x → r2RealLe x b := ⟨qx, fun _ hx => hx.2.1⟩
  rcases r2_real_has_sup S hS_ne hS_bdd with ⟨s, hs_ub, hs_lub⟩
  have hps : r2RealLe px s := hs_ub px hpx_S
  have hsq : r2RealLe s qx := hs_lub qx (fun _ hx => hx.2.1)
  rcases hcov s hps hsq with hus | hvs
  · rcases hu (s, py) hus with ⟨x1, x2, y1, y2, ⟨hx1, hx2, hy1, hy2⟩, hsub⟩
    rcases r2_real_lt_or_ge s qx with hlt_sq | hge_qs
    · exfalso
      have hlo : Spec.Real.lt s (r2RealMin x2 qx) := r2_real_lt_min hx2 hlt_sq
      rcases r2_exists_rat_between hlo with ⟨qr, hsr, hrmin⟩
      let r := r2OfRat qr
      have hrS : S r := by
        refine ⟨r2_real_le_trans hps (r2_real_le_of_lt hsr), r2_real_le_of_lt (r2_real_lt_of_lt_of_le hrmin (r2_real_min_le_right x2 qx)), ?_⟩
        intro t hpt htr
        rcases r2_real_lt_or_ge t s with hts | hst
        · have hnot : ¬ r2RealLe s t := by rw [r2_real_le_iff_not_lt]; exact fun h => h hts
          have hex : ∃ x, S x ∧ Spec.Real.lt t x := by
            apply Classical.byContradiction
            intro hno
            apply hnot
            apply hs_lub t
            intro x hx
            rw [r2_real_le_iff_not_lt]
            exact fun hlt => hno ⟨x, hx, hlt⟩
          rcases hex with ⟨x, hx, htx⟩
          exact hx.2.2 t hpt (r2_real_le_of_lt htx)
        · exact hsub (t, py) ⟨r2_real_lt_of_lt_of_le hx1 hst,
            r2_real_lt_of_le_of_lt htr (r2_real_lt_of_lt_of_le hrmin (r2_real_min_le_left x2 qx)), hy1, hy2⟩
      exact r2_real_lt_irrefl s (r2_real_lt_of_lt_of_le hsr (hs_ub r hrS))
    · exact ⟨qx, hpq, fun _ h => h, by
        have hsq_eq : s = qx := by
          have hcut : s.cut = qx.cut := funext fun r => propext ⟨hsq r, hge_qs r⟩
          cases s; cases qx; cases hcut; rfl
        rw [← hsq_eq]; exact hus, hvq⟩
  · rcases hv (s, py) hvs with ⟨x1, x2, y1, y2, ⟨hx1, hx2, hy1, hy2⟩, hsub⟩
    rcases r2_real_lt_or_ge px s with hpxs | hspx
    · have hlo : Spec.Real.lt (r2RealMax px x1) s := r2_real_max_lt hpxs hx1
      rcases r2_exists_rat_between hlo with ⟨qt, hqt1, hqt2⟩
      let t := r2OfRat qt
      have hts : Spec.Real.lt t s := hqt2
      have hex : ∃ x, S x ∧ Spec.Real.lt t x := by
        have hnot : ¬ r2RealLe s t := by rw [r2_real_le_iff_not_lt]; exact fun h => h hts
        apply Classical.byContradiction
        intro hno; apply hnot; apply hs_lub t
        intro x hx; rw [r2_real_le_iff_not_lt]; exact fun hlt => hno ⟨x, hx, hlt⟩
      rcases hex with ⟨x, hx, htx⟩
      have hpt : r2RealLe px t := r2_real_le_of_lt (r2_real_lt_of_le_of_lt (r2_real_le_max_left px x1) hqt1)
      have htq : r2RealLe t qx := r2_real_le_trans (r2_real_le_of_lt hts) hsq
      refine ⟨t, hpt, htq, hx.2.2 t hpt (r2_real_le_of_lt htx), hsub (t, py) ⟨?_, ?_, hy1, hy2⟩⟩
      · exact r2_real_lt_of_le_of_lt (r2_real_le_max_right px x1) hqt1
      · exact r2_real_lt_trans hts hx2
    · have hps_eq : px = s := by
        have hcut : px.cut = s.cut := funext fun r => propext ⟨hps r, hspx r⟩
        cases px; cases s; cases hcut; rfl
      rw [← hps_eq] at hvs
      exact ⟨px, fun _ h => h, hpq, hup, hvs⟩

theorem r2_vert_segment_connected {px py qy : Spec.Real} (hpq : r2RealLe py qy)
    {u v : Spec.Region} (hu : Spec.IsOpen u) (hv : Spec.IsOpen v)
    (hcov : ∀ t, r2RealLe py t → r2RealLe t qy → u (px, t) ∨ v (px, t))
    (hup : u (px, py)) (hvq : v (px, qy)) :
    ∃ y, r2RealLe py y ∧ r2RealLe y qy ∧ u (px, y) ∧ v (px, y) := by
  let u' : Spec.Region := fun z => u (z.2, z.1)
  let v' : Spec.Region := fun z => v (z.2, z.1)
  have hu' : Spec.IsOpen u' := fun (y, x) hyx => by
    rcases hu (x, y) hyx with ⟨x1, x2, y1, y2, ⟨hx1, hx2, hy1, hy2⟩, hsub⟩
    exact ⟨y1, y2, x1, x2, ⟨hy1, hy2, hx1, hx2⟩, fun (yw, xw) hw => hsub (xw, yw) ⟨hw.2.2.1, hw.2.2.2, hw.1, hw.2.1⟩⟩
  have hv' : Spec.IsOpen v' := fun (y, x) hyx => by
    rcases hv (x, y) hyx with ⟨x1, x2, y1, y2, ⟨hx1, hx2, hy1, hy2⟩, hsub⟩
    exact ⟨y1, y2, x1, x2, ⟨hy1, hy2, hx1, hx2⟩, fun (yw, xw) hw => hsub (xw, yw) ⟨hw.2.2.1, hw.2.2.2, hw.1, hw.2.1⟩⟩
  exact r2_horiz_segment_connected hpq hu' hv' (fun t h1 h2 => hcov t h1 h2) hup hvq

theorem r2_openRect_isConnected (x1 x2 y1 y2 : Spec.Real) :
    Spec.IsConnected (Spec.OpenRect x1 x2 y1 y2) := by
  intro u v hu hv hcov ⟨⟨px, py⟩, hpR, hpu⟩ ⟨⟨qx, qy⟩, hqR, hqv⟩
  have hmid : (∀ w, Spec.OpenRect x1 x2 y1 y2 w → u w ∧ v w → False) → False := by
    intro hdisj
    have hqxpy_u : u (qx, py) := by
      rcases r2_real_lt_or_ge qx px with hqp | hpq
      · cases Classical.em (u (qx, py)) with
        | inl h => exact h
        | inr hnu =>
          have hvq_py : v (qx, py) := (hcov (qx, py) ⟨hqR.1, hqR.2.1, hpR.2.2.1, hpR.2.2.2⟩).elim (fun h => absurd h hnu) id
          exfalso
          have ⟨x, hx1, hx2, hux, hvx⟩ := r2_horiz_segment_connected (r2_real_le_of_lt hqp) hv hu
            (fun t ht1 ht2 => (hcov (t, py) ⟨r2_real_lt_of_lt_of_le hqR.1 ht1, r2_real_lt_of_le_of_lt ht2 hpR.2.1, hpR.2.2.1, hpR.2.2.2⟩).symm)
            hvq_py hpu
          exact hdisj (x, py) ⟨r2_real_lt_of_lt_of_le hqR.1 hx1, r2_real_lt_of_le_of_lt hx2 hpR.2.1, hpR.2.2.1, hpR.2.2.2⟩ ⟨hvx, hux⟩
      · cases Classical.em (u (qx, py)) with
        | inl h => exact h
        | inr hnu =>
          have hvq_py : v (qx, py) := (hcov (qx, py) ⟨hqR.1, hqR.2.1, hpR.2.2.1, hpR.2.2.2⟩).elim (fun h => absurd h hnu) id
          exfalso
          have ⟨x, hx1, hx2, hux, hvx⟩ := r2_horiz_segment_connected hpq hu hv
            (fun t ht1 ht2 => hcov (t, py) ⟨r2_real_lt_of_lt_of_le hpR.1 ht1, r2_real_lt_of_le_of_lt ht2 hqR.2.1, hpR.2.2.1, hpR.2.2.2⟩)
            hpu hvq_py
          exact hdisj (x, py) ⟨r2_real_lt_of_lt_of_le hpR.1 hx1, r2_real_lt_of_le_of_lt hx2 hqR.2.1, hpR.2.2.1, hpR.2.2.2⟩ ⟨hux, hvx⟩
    rcases r2_real_lt_or_ge qy py with hqp | hpq
    · have ⟨y, hy1, hy2, hvy, huy⟩ := r2_vert_segment_connected (r2_real_le_of_lt hqp) hv hu
        (fun t ht1 ht2 => (hcov (qx, t) ⟨hqR.1, hqR.2.1, r2_real_lt_of_lt_of_le hqR.2.2.1 ht1, r2_real_lt_of_le_of_lt ht2 hpR.2.2.2⟩).symm)
        hqv hqxpy_u
      exact hdisj (qx, y) ⟨hqR.1, hqR.2.1, r2_real_lt_of_lt_of_le hqR.2.2.1 hy1, r2_real_lt_of_le_of_lt hy2 hpR.2.2.2⟩ ⟨huy, hvy⟩
    · have ⟨y, hy1, hy2, huy, hvy⟩ := r2_vert_segment_connected hpq hu hv
        (fun t ht1 ht2 => hcov (qx, t) ⟨hqR.1, hqR.2.1, r2_real_lt_of_lt_of_le hpR.2.2.1 ht1, r2_real_lt_of_le_of_lt ht2 hqR.2.2.2⟩)
        hqxpy_u hqv
      exact hdisj (qx, y) ⟨hqR.1, hqR.2.1, r2_real_lt_of_lt_of_le hpR.2.2.1 hy1, r2_real_lt_of_le_of_lt hy2 hqR.2.2.2⟩ ⟨huy, hvy⟩
  exact Classical.byContradiction fun hno => hmid fun w hw ⟨huw, hvw⟩ => hno ⟨w, hw, huw, hvw⟩

theorem r2_isConnected_of_openRect_pair {r : Spec.Region}
    (hbridge : ∀ z1 z2, r z1 → r z2 → ∃ a b c d, Spec.OpenRect a b c d z1 ∧ Spec.OpenRect a b c d z2 ∧ ∀ w, Spec.OpenRect a b c d w → r w) :
    Spec.IsConnected r := by
  intro u v hu hv hcov ⟨z1, hz1, hu1⟩ ⟨z2, hz2, hv2⟩
  rcases hbridge z1 z2 hz1 hz2 with ⟨a, b, c, d, hR1, hR2, hsub⟩
  rcases r2_openRect_isConnected a b c d u v hu hv (fun w hw => hcov w (hsub w hw)) ⟨z1, hR1, hu1⟩ ⟨z2, hR2, hv2⟩ with ⟨w, hwR, hwu, hwv⟩
  exact ⟨w, hsub w hwR, hwu, hwv⟩

theorem r2_isConnected_union {r1 r2 : Spec.Region}
    (hc1 : Spec.IsConnected r1) (hc2 : Spec.IsConnected r2) (hinter : ∃ z0, r1 z0 ∧ r2 z0) :
    Spec.IsConnected (fun z => r1 z ∨ r2 z) := by
  intro u v hu hv hcov ⟨z1, hz1, hu1⟩ ⟨z2, hz2, hv2⟩
  rcases hinter with ⟨z0, h01, h02⟩
  rcases hcov z0 (Or.inl h01) with hu0 | hv0
  · rcases hz2 with hz2_1 | hz2_2
    · rcases hc1 u v hu hv (fun w hw => hcov w (Or.inl hw)) ⟨z0, h01, hu0⟩ ⟨z2, hz2_1, hv2⟩ with ⟨w, hw, hwu, hwv⟩
      exact ⟨w, Or.inl hw, hwu, hwv⟩
    · rcases hc2 u v hu hv (fun w hw => hcov w (Or.inr hw)) ⟨z0, h02, hu0⟩ ⟨z2, hz2_2, hv2⟩ with ⟨w, hw, hwu, hwv⟩
      exact ⟨w, Or.inr hw, hwu, hwv⟩
  · rcases hz1 with hz1_1 | hz1_2
    · rcases hc1 u v hu hv (fun w hw => hcov w (Or.inl hw)) ⟨z1, hz1_1, hu1⟩ ⟨z0, h01, hv0⟩ with ⟨w, hw, hwu, hwv⟩
      exact ⟨w, Or.inl hw, hwu, hwv⟩
    · rcases hc2 u v hu hv (fun w hw => hcov w (Or.inr hw)) ⟨z1, hz1_2, hu1⟩ ⟨z0, h02, hv0⟩ with ⟨w, hw, hwu, hwv⟩
      exact ⟨w, Or.inr hw, hwu, hwv⟩

/-!
## 6. Corner Sharpness (`quadrantMap`: 4 Open Quadrants at `(0,0)` Are `ColorableWith 2`)
-/

def r2Int (n : Int) : Spec.Real :=
  r2OfRat { num := n, den := 1, den_pos := Nat.zero_lt_one, reduced := Nat.gcd_one_right _ }

def r2Half (n : Int) : Spec.Real :=
  r2OfRat (r2RatMkNorm n 2 (by decide))

theorem r2Int_lt_iff (a b : Int) : Spec.Real.lt (r2Int a) (r2Int b) ↔ a < b := by
  unfold r2Int
  rw [r2_ofRat_lt_iff]
  unfold Spec.Rat.lt
  dsimp
  rw [Int.mul_one, Int.mul_one]

theorem r2Int_lt_half (a n : Int) (h : 2 * a < n) : Spec.Real.lt (r2Int a) (r2Half n) := by
  unfold r2Int r2Half
  rw [r2_ofRat_lt_iff, r2_rat_lt_mkNorm_iff]
  dsimp
  omega

theorem r2Half_lt_int (n b : Int) (h : n < 2 * b) : Spec.Real.lt (r2Half n) (r2Int b) := by
  unfold r2Int r2Half
  rw [r2_ofRat_lt_iff, r2_rat_mkNorm_lt_iff]
  dsimp
  omega

def quad0 : Spec.Region := fun (x, y) => Spec.Real.lt (r2Int 0) x ∧ Spec.Real.lt (r2Int 0) y
def quad1 : Spec.Region := fun (x, y) => Spec.Real.lt x (r2Int 0) ∧ Spec.Real.lt (r2Int 0) y
def quad2 : Spec.Region := fun (x, y) => Spec.Real.lt x (r2Int 0) ∧ Spec.Real.lt y (r2Int 0)
def quad3 : Spec.Region := fun (x, y) => Spec.Real.lt (r2Int 0) x ∧ Spec.Real.lt y (r2Int 0)

def quadrantMap : Spec.Map := fun z1 z2 =>
  (quad0 z1 ∧ quad0 z2) ∨ (quad1 z1 ∧ quad1 z2) ∨ (quad2 z1 ∧ quad2 z2) ∨ (quad3 z1 ∧ quad3 z2)

def quadrantChecker : Spec.Map := fun z1 z2 =>
  ((quad0 z1 ∨ quad2 z1) ∧ (quad0 z2 ∨ quad2 z2)) ∨
  ((quad1 z1 ∨ quad3 z1) ∧ (quad1 z2 ∨ quad3 z2))

theorem quad_pairwise_disjoint (z : Spec.Point) :
    ¬ (quad0 z ∧ quad1 z) ∧ ¬ (quad0 z ∧ quad2 z) ∧ ¬ (quad0 z ∧ quad3 z) ∧
    ¬ (quad1 z ∧ quad2 z) ∧ ¬ (quad1 z ∧ quad3 z) ∧ ¬ (quad2 z ∧ quad3 z) := by
  rcases z with ⟨x, y⟩
  unfold quad0 quad1 quad2 quad3
  refine ⟨fun ⟨h0, h1⟩ => r2_real_lt_asymm h0.1 h1.1,
          fun ⟨h0, h2⟩ => r2_real_lt_asymm h0.1 h2.1,
          fun ⟨h0, h3⟩ => r2_real_lt_asymm h0.2 h3.2,
          fun ⟨h1, h2⟩ => r2_real_lt_asymm h1.2 h2.2,
          fun ⟨h1, h3⟩ => r2_real_lt_asymm h1.1 h3.1,
          fun ⟨h2, h3⟩ => r2_real_lt_asymm h2.1 h3.1⟩

/-- **Check 6a (`quadrantMap_simple`):** The 4 open quadrants form a valid `Spec.SimpleMap`. -/
theorem quadrantMap_simple : Spec.SimpleMap quadrantMap := by
  have hdisj := quad_pairwise_disjoint
  refine { symm := ?_, trans := ?_, isOpen := ?_, isConnected := ?_ }
  · intro z1 z2 h
    rcases h with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
    · exact Or.inl ⟨b, a⟩
    · exact Or.inr (Or.inl ⟨b, a⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨b, a⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨b, a⟩))
  · intro z1 z2 z3 h12 h23
    rcases h12 with ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
    rcases h23 with ⟨b2, b3⟩ | ⟨b2, b3⟩ | ⟨b2, b3⟩ | ⟨b2, b3⟩
    · exact Or.inl ⟨a1, b3⟩
    · exact absurd ⟨a2, b2⟩ (hdisj z2).1
    · exact absurd ⟨a2, b2⟩ (hdisj z2).2.1
    · exact absurd ⟨a2, b2⟩ (hdisj z2).2.2.1
    · exact absurd ⟨b2, a2⟩ (hdisj z2).1
    · exact Or.inr (Or.inl ⟨a1, b3⟩)
    · exact absurd ⟨a2, b2⟩ (hdisj z2).2.2.2.1
    · exact absurd ⟨a2, b2⟩ (hdisj z2).2.2.2.2.1
    · exact absurd ⟨b2, a2⟩ (hdisj z2).2.1
    · exact absurd ⟨b2, a2⟩ (hdisj z2).2.2.2.1
    · exact Or.inr (Or.inr (Or.inl ⟨a1, b3⟩))
    · exact absurd ⟨a2, b2⟩ (hdisj z2).2.2.2.2.2
    · exact absurd ⟨b2, a2⟩ (hdisj z2).2.2.1
    · exact absurd ⟨b2, a2⟩ (hdisj z2).2.2.2.2.1
    · exact absurd ⟨b2, a2⟩ (hdisj z2).2.2.2.2.2
    · exact Or.inr (Or.inr (Or.inr ⟨a1, b3⟩))
  · intro z w hw
    rcases hw with ⟨h0, w0⟩ | ⟨h1, w1⟩ | ⟨h2, w2⟩ | ⟨h3, w3⟩
    · rcases r2_real_exists_gt w.1 with ⟨x2, hx2⟩
      rcases r2_real_exists_gt w.2 with ⟨y2, hy2⟩
      exact ⟨r2Int 0, x2, r2Int 0, y2, ⟨w0.1, hx2, w0.2, hy2⟩, fun u hu => Or.inl ⟨h0, hu.1, hu.2.2.1⟩⟩
    · rcases r2_real_exists_lt w.1 with ⟨x1, hx1⟩
      rcases r2_real_exists_gt w.2 with ⟨y2, hy2⟩
      exact ⟨x1, r2Int 0, r2Int 0, y2, ⟨hx1, w1.1, w1.2, hy2⟩, fun u hu => Or.inr (Or.inl ⟨h1, hu.2.1, hu.2.2.1⟩)⟩
    · rcases r2_real_exists_lt w.1 with ⟨x1, hx1⟩
      rcases r2_real_exists_lt w.2 with ⟨y1, hy1⟩
      exact ⟨x1, r2Int 0, y1, r2Int 0, ⟨hx1, w2.1, hy1, w2.2⟩, fun u hu => Or.inr (Or.inr (Or.inl ⟨h2, hu.2.1, hu.2.2.2⟩))⟩
    · rcases r2_real_exists_gt w.1 with ⟨x2, hx2⟩
      rcases r2_real_exists_lt w.2 with ⟨y1, hy1⟩
      exact ⟨r2Int 0, x2, y1, r2Int 0, ⟨w3.1, hx2, hy1, w3.2⟩, fun u hu => Or.inr (Or.inr (Or.inr ⟨h3, hu.1, hu.2.2.2⟩))⟩
  · intro z
    by_cases hz0 : quad0 z
    · have hEq : ∀ w, quadrantMap z w ↔ quad0 w := fun w => ⟨fun h => by
        rcases h with ⟨_, w0⟩ | ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨h3, _⟩
        · exact w0
        · exact absurd ⟨hz0, h1⟩ (hdisj z).1
        · exact absurd ⟨hz0, h2⟩ (hdisj z).2.1
        · exact absurd ⟨hz0, h3⟩ (hdisj z).2.2.1, fun w0 => Or.inl ⟨hz0, w0⟩⟩
      have hc : Spec.IsConnected quad0 := r2_isConnected_of_openRect_pair fun p q hp hq => by
        rcases r2_real_exists_gt (r2RealMax p.1 q.1) with ⟨x2, hx2⟩
        rcases r2_real_exists_gt (r2RealMax p.2 q.2) with ⟨y2, hy2⟩
        exact ⟨r2Int 0, x2, r2Int 0, y2,
          ⟨hp.1, r2_real_lt_of_le_of_lt (r2_real_le_max_left p.1 q.1) hx2, hp.2, r2_real_lt_of_le_of_lt (r2_real_le_max_left p.2 q.2) hy2⟩,
          ⟨hq.1, r2_real_lt_of_le_of_lt (r2_real_le_max_right p.1 q.1) hx2, hq.2, r2_real_lt_of_le_of_lt (r2_real_le_max_right p.2 q.2) hy2⟩,
          fun w hw => ⟨hw.1, hw.2.2.1⟩⟩
      simpa only [funext fun w => propext (hEq w)] using hc
    · by_cases hz1 : quad1 z
      · have hEq : ∀ w, quadrantMap z w ↔ quad1 w := fun w => ⟨fun h => by
          rcases h with ⟨h0, _⟩ | ⟨_, w1⟩ | ⟨h2, _⟩ | ⟨h3, _⟩
          · exact absurd ⟨h0, hz1⟩ (hdisj z).1
          · exact w1
          · exact absurd ⟨hz1, h2⟩ (hdisj z).2.2.2.1
          · exact absurd ⟨hz1, h3⟩ (hdisj z).2.2.2.2.1, fun w1 => Or.inr (Or.inl ⟨hz1, w1⟩)⟩
        have hc : Spec.IsConnected quad1 := r2_isConnected_of_openRect_pair fun p q hp hq => by
          rcases r2_real_exists_lt (r2RealMin p.1 q.1) with ⟨x1, hx1⟩
          rcases r2_real_exists_gt (r2RealMax p.2 q.2) with ⟨y2, hy2⟩
          exact ⟨x1, r2Int 0, r2Int 0, y2,
            ⟨r2_real_lt_of_lt_of_le hx1 (r2_real_min_le_left p.1 q.1), hp.1, hp.2, r2_real_lt_of_le_of_lt (r2_real_le_max_left p.2 q.2) hy2⟩,
            ⟨r2_real_lt_of_lt_of_le hx1 (r2_real_min_le_right p.1 q.1), hq.1, hq.2, r2_real_lt_of_le_of_lt (r2_real_le_max_right p.2 q.2) hy2⟩,
            fun w hw => ⟨hw.2.1, hw.2.2.1⟩⟩
        simpa only [funext fun w => propext (hEq w)] using hc
      · by_cases hz2 : quad2 z
        · have hEq : ∀ w, quadrantMap z w ↔ quad2 w := fun w => ⟨fun h => by
            rcases h with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨_, w2⟩ | ⟨h3, _⟩
            · exact absurd ⟨h0, hz2⟩ (hdisj z).2.1
            · exact absurd ⟨h1, hz2⟩ (hdisj z).2.2.2.1
            · exact w2
            · exact absurd ⟨hz2, h3⟩ (hdisj z).2.2.2.2.2, fun w2 => Or.inr (Or.inr (Or.inl ⟨hz2, w2⟩))⟩
          have hc : Spec.IsConnected quad2 := r2_isConnected_of_openRect_pair fun p q hp hq => by
            rcases r2_real_exists_lt (r2RealMin p.1 q.1) with ⟨x1, hx1⟩
            rcases r2_real_exists_lt (r2RealMin p.2 q.2) with ⟨y1, hy1⟩
            exact ⟨x1, r2Int 0, y1, r2Int 0,
              ⟨r2_real_lt_of_lt_of_le hx1 (r2_real_min_le_left p.1 q.1), hp.1, r2_real_lt_of_lt_of_le hy1 (r2_real_min_le_left p.2 q.2), hp.2⟩,
              ⟨r2_real_lt_of_lt_of_le hx1 (r2_real_min_le_right p.1 q.1), hq.1, r2_real_lt_of_lt_of_le hy1 (r2_real_min_le_right p.2 q.2), hq.2⟩,
              fun w hw => ⟨hw.2.1, hw.2.2.2⟩⟩
          simpa only [funext fun w => propext (hEq w)] using hc
        · by_cases hz3 : quad3 z
          · have hEq : ∀ w, quadrantMap z w ↔ quad3 w := fun w => ⟨fun h => by
              rcases h with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨_, w3⟩
              · exact absurd ⟨h0, hz3⟩ (hdisj z).2.2.1
              · exact absurd ⟨h1, hz3⟩ (hdisj z).2.2.2.2.1
              · exact absurd ⟨h2, hz3⟩ (hdisj z).2.2.2.2.2
              · exact w3, fun w3 => Or.inr (Or.inr (Or.inr ⟨hz3, w3⟩))⟩
            have hc : Spec.IsConnected quad3 := r2_isConnected_of_openRect_pair fun p q hp hq => by
              rcases r2_real_exists_gt (r2RealMax p.1 q.1) with ⟨x2, hx2⟩
              rcases r2_real_exists_lt (r2RealMin p.2 q.2) with ⟨y1, hy1⟩
              exact ⟨r2Int 0, x2, y1, r2Int 0,
                ⟨hp.1, r2_real_lt_of_le_of_lt (r2_real_le_max_left p.1 q.1) hx2, r2_real_lt_of_lt_of_le hy1 (r2_real_min_le_left p.2 q.2), hp.2⟩,
                ⟨hq.1, r2_real_lt_of_le_of_lt (r2_real_le_max_right p.1 q.1) hx2, r2_real_lt_of_lt_of_le hy1 (r2_real_min_le_right p.2 q.2), hq.2⟩,
                fun w hw => ⟨hw.1, hw.2.2.2⟩⟩
            simpa only [funext fun w => propext (hEq w)] using hc
          · have hEmpty : ∀ w, quadrantMap z w ↔ False := fun w => ⟨fun h => by
              rcases h with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨h3, _⟩
              · exact hz0 h0
              · exact hz1 h1
              · exact hz2 h2
              · exact hz3 h3, False.elim⟩
            intro u v hu hv hcov ⟨w, hw, _⟩
            exact absurd ((hEmpty w).mp hw) False.elim

theorem r2_real_le_refl (x : Spec.Real) : r2RealLe x x := fun _ h => h

theorem r2_closure_mono {r1 r2 : Spec.Region} {z : Spec.Point}
    (hsub : ∀ w, r1 w → r2 w) (hcl : Spec.Closure r1 z) : Spec.Closure r2 z :=
  fun u hu hzu => let ⟨w, hw, hr⟩ := hcl u hu hzu; ⟨w, hw, hsub w hr⟩

theorem quadrantMap_sub_of_quad0 {z : Spec.Point} (hz : quad0 z) :
    ∀ w, quadrantMap z w ↔ quad0 w := fun w => ⟨fun h => by
  have hdisj := quad_pairwise_disjoint z
  rcases h with ⟨_, w0⟩ | ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨h3, _⟩
  · exact w0
  · exact absurd ⟨hz, h1⟩ hdisj.1
  · exact absurd ⟨hz, h2⟩ hdisj.2.1
  · exact absurd ⟨hz, h3⟩ hdisj.2.2.1, fun w0 => Or.inl ⟨hz, w0⟩⟩

theorem quadrantMap_sub_of_quad1 {z : Spec.Point} (hz : quad1 z) :
    ∀ w, quadrantMap z w ↔ quad1 w := fun w => ⟨fun h => by
  have hdisj := quad_pairwise_disjoint z
  rcases h with ⟨h0, _⟩ | ⟨_, w1⟩ | ⟨h2, _⟩ | ⟨h3, _⟩
  · exact absurd ⟨h0, hz⟩ hdisj.1
  · exact w1
  · exact absurd ⟨hz, h2⟩ hdisj.2.2.2.1
  · exact absurd ⟨hz, h3⟩ hdisj.2.2.2.2.1, fun w1 => Or.inr (Or.inl ⟨hz, w1⟩)⟩

theorem quadrantMap_sub_of_quad2 {z : Spec.Point} (hz : quad2 z) :
    ∀ w, quadrantMap z w ↔ quad2 w := fun w => ⟨fun h => by
  have hdisj := quad_pairwise_disjoint z
  rcases h with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨_, w2⟩ | ⟨h3, _⟩
  · exact absurd ⟨h0, hz⟩ hdisj.2.1
  · exact absurd ⟨h1, hz⟩ hdisj.2.2.2.1
  · exact w2
  · exact absurd ⟨hz, h3⟩ hdisj.2.2.2.2.2, fun w2 => Or.inr (Or.inr (Or.inl ⟨hz, w2⟩))⟩

theorem quadrantMap_sub_of_quad3 {z : Spec.Point} (hz : quad3 z) :
    ∀ w, quadrantMap z w ↔ quad3 w := fun w => ⟨fun h => by
  have hdisj := quad_pairwise_disjoint z
  rcases h with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨_, w3⟩
  · exact absurd ⟨h0, hz⟩ hdisj.2.2.1
  · exact absurd ⟨h1, hz⟩ hdisj.2.2.2.2.1
  · exact absurd ⟨h2, hz⟩ hdisj.2.2.2.2.2
  · exact w3, fun w3 => Or.inr (Or.inr (Or.inr ⟨hz, w3⟩))⟩

/-- **Check 6b (`quadrantMap_colorable2`):** `quadrantMap` is `ColorableWith 2` because the shared
    corner `(0, 0)` fails `Spec.notCorner` (4 regions meet there). -/
theorem quadrantMap_colorable2 : Spec.ColorableWith 2 quadrantMap := by
  have hdisj := quad_pairwise_disjoint
  refine ⟨quadrantChecker, { symm := ?_, trans := ?_, sub_domain := ?_, covers := ?_, proper_adj := ?_ }, ?_⟩
  · intro z1 z2 h
    rcases h with ⟨a, b⟩ | ⟨a, b⟩
    · exact Or.inl ⟨b, a⟩
    · exact Or.inr ⟨b, a⟩
  · intro z1 z2 z3 h12 h23
    rcases h12 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases h23 with ⟨b2, b3⟩ | ⟨b2, b3⟩
    · exact Or.inl ⟨a1, b3⟩
    · exfalso; rcases a2 with a0 | a2 <;> rcases b2 with b1 | b3 <;>
        first | exact (hdisj z2).1 ⟨a0, b1⟩ | exact (hdisj z2).2.2.1 ⟨a0, b3⟩
              | exact (hdisj z2).2.2.2.1 ⟨b1, a2⟩ | exact (hdisj z2).2.2.2.2.2 ⟨a2, b3⟩
    · exfalso; rcases a2 with a1 | a3 <;> rcases b2 with b0 | b2 <;>
        first | exact (hdisj z2).1 ⟨b0, a1⟩ | exact (hdisj z2).2.2.1 ⟨b0, a3⟩
              | exact (hdisj z2).2.2.2.1 ⟨a1, b2⟩ | exact (hdisj z2).2.2.2.2.2 ⟨b2, a3⟩
    · exact Or.inr ⟨a1, b3⟩
  · intro z hz
    rcases hz with ⟨a | c, _⟩ | ⟨b | d, _⟩
    · exact Or.inl ⟨a, a⟩
    · exact Or.inr (Or.inr (Or.inl ⟨c, c⟩))
    · exact Or.inr (Or.inl ⟨b, b⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨d, d⟩))
  · intro z w hmw
    rcases hmw with ⟨h0, w0⟩ | ⟨h1, w1⟩ | ⟨h2, w2⟩ | ⟨h3, w3⟩
    · exact Or.inl ⟨Or.inl h0, Or.inl w0⟩
    · exact Or.inr ⟨Or.inl h1, Or.inl w1⟩
    · exact Or.inl ⟨Or.inr h2, Or.inr w2⟩
    · exact Or.inr ⟨Or.inr h3, Or.inr w3⟩
  · intro z1 z2 hk ⟨b, hnotCorner, hcl1, hcl2⟩
    have hreal_eq : ∀ {a c : Spec.Real}, r2RealLe a c → r2RealLe c a → a = c := fun {a c} h1 h2 => by
      have hcut : a.cut = c.cut := funext fun r => propext ⟨h1 r, h2 r⟩
      cases a; cases c; cases hcut; rfl
    have hcl_bounds0 : Spec.Closure quad0 b → r2RealLe (r2Int 0) b.1 ∧ r2RealLe (r2Int 0) b.2 := by
      intro hcl
      refine ⟨?_, ?_⟩
      · rw [r2_real_le_iff_not_lt]; intro hb
        rcases r2_real_exists_lt b.1 with ⟨x1, hx1⟩; rcases r2_real_exists_lt b.2 with ⟨y1, hy1⟩
        rcases r2_real_exists_gt b.2 with ⟨y2, hy2⟩
        rcases hcl (Spec.OpenRect x1 (r2Int 0) y1 y2) (r2_openRect_isOpen _ _ _ _) ⟨hx1, hb, hy1, hy2⟩ with ⟨w, hw, hq⟩
        exact r2_real_lt_asymm hw.2.1 hq.1
      · rw [r2_real_le_iff_not_lt]; intro hb
        rcases r2_real_exists_lt b.1 with ⟨x1, hx1⟩; rcases r2_real_exists_gt b.1 with ⟨x2, hx2⟩
        rcases r2_real_exists_lt b.2 with ⟨y1, hy1⟩
        rcases hcl (Spec.OpenRect x1 x2 y1 (r2Int 0)) (r2_openRect_isOpen _ _ _ _) ⟨hx1, hx2, hy1, hb⟩ with ⟨w, hw, hq⟩
        exact r2_real_lt_asymm hw.2.2.2 hq.2
    have hcl_bounds1 : Spec.Closure quad1 b → r2RealLe b.1 (r2Int 0) ∧ r2RealLe (r2Int 0) b.2 := by
      intro hcl
      refine ⟨?_, ?_⟩
      · rw [r2_real_le_iff_not_lt]; intro hb
        rcases r2_real_exists_gt b.1 with ⟨x2, hx2⟩; rcases r2_real_exists_lt b.2 with ⟨y1, hy1⟩
        rcases r2_real_exists_gt b.2 with ⟨y2, hy2⟩
        rcases hcl (Spec.OpenRect (r2Int 0) x2 y1 y2) (r2_openRect_isOpen _ _ _ _) ⟨hb, hx2, hy1, hy2⟩ with ⟨w, hw, hq⟩
        exact r2_real_lt_asymm hw.1 hq.1
      · rw [r2_real_le_iff_not_lt]; intro hb
        rcases r2_real_exists_lt b.1 with ⟨x1, hx1⟩; rcases r2_real_exists_gt b.1 with ⟨x2, hx2⟩
        rcases r2_real_exists_lt b.2 with ⟨y1, hy1⟩
        rcases hcl (Spec.OpenRect x1 x2 y1 (r2Int 0)) (r2_openRect_isOpen _ _ _ _) ⟨hx1, hx2, hy1, hb⟩ with ⟨w, hw, hq⟩
        exact r2_real_lt_asymm hw.2.2.2 hq.2
    have hcl_bounds2 : Spec.Closure quad2 b → r2RealLe b.1 (r2Int 0) ∧ r2RealLe b.2 (r2Int 0) := by
      intro hcl
      refine ⟨?_, ?_⟩
      · rw [r2_real_le_iff_not_lt]; intro hb
        rcases r2_real_exists_gt b.1 with ⟨x2, hx2⟩; rcases r2_real_exists_lt b.2 with ⟨y1, hy1⟩
        rcases r2_real_exists_gt b.2 with ⟨y2, hy2⟩
        rcases hcl (Spec.OpenRect (r2Int 0) x2 y1 y2) (r2_openRect_isOpen _ _ _ _) ⟨hb, hx2, hy1, hy2⟩ with ⟨w, hw, hq⟩
        exact r2_real_lt_asymm hw.1 hq.1
      · rw [r2_real_le_iff_not_lt]; intro hb
        rcases r2_real_exists_lt b.1 with ⟨x1, hx1⟩; rcases r2_real_exists_gt b.1 with ⟨x2, hx2⟩
        rcases r2_real_exists_gt b.2 with ⟨y2, hy2⟩
        rcases hcl (Spec.OpenRect x1 x2 (r2Int 0) y2) (r2_openRect_isOpen _ _ _ _) ⟨hx1, hx2, hb, hy2⟩ with ⟨w, hw, hq⟩
        exact r2_real_lt_asymm hw.2.2.1 hq.2
    have hcl_bounds3 : Spec.Closure quad3 b → r2RealLe (r2Int 0) b.1 ∧ r2RealLe b.2 (r2Int 0) := by
      intro hcl
      refine ⟨?_, ?_⟩
      · rw [r2_real_le_iff_not_lt]; intro hb
        rcases r2_real_exists_lt b.1 with ⟨x1, hx1⟩; rcases r2_real_exists_lt b.2 with ⟨y1, hy1⟩
        rcases r2_real_exists_gt b.2 with ⟨y2, hy2⟩
        rcases hcl (Spec.OpenRect x1 (r2Int 0) y1 y2) (r2_openRect_isOpen _ _ _ _) ⟨hx1, hb, hy1, hy2⟩ with ⟨w, hw, hq⟩
        exact r2_real_lt_asymm hw.2.1 hq.1
      · rw [r2_real_le_iff_not_lt]; intro hb
        rcases r2_real_exists_lt b.1 with ⟨x1, hx1⟩; rcases r2_real_exists_gt b.1 with ⟨x2, hx2⟩
        rcases r2_real_exists_gt b.2 with ⟨y2, hy2⟩
        rcases hcl (Spec.OpenRect x1 x2 (r2Int 0) y2) (r2_openRect_isOpen _ _ _ _) ⟨hx1, hx2, hb, hy2⟩ with ⟨w, hw, hq⟩
        exact r2_real_lt_asymm hw.2.2.1 hq.2
    have hOriginFalse : b = (r2Int 0, r2Int 0) → False := by
      intro hborig
      rcases hnotCorner with ⟨f, hf⟩
      let p0 : Spec.Point := (r2Int 1, r2Int 1)
      let p1 : Spec.Point := (r2Int (-1), r2Int 1)
      let p2 : Spec.Point := (r2Int (-1), r2Int (-1))
      have h01 : Spec.Real.lt (r2Int 0) (r2Int 1) := (r2Int_lt_iff 0 1).mpr (by omega)
      have hm10 : Spec.Real.lt (r2Int (-1)) (r2Int 0) := (r2Int_lt_iff (-1) 0).mpr (by omega)
      have hp0q : quad0 p0 := ⟨h01, h01⟩
      have hp1q : quad1 p1 := ⟨hm10, h01⟩
      have hp2q : quad2 p2 := ⟨hm10, hm10⟩
      have hcl_orig : ∀ q : Spec.Region, Spec.Closure q (r2Int 0, r2Int 0) → Spec.Closure q b := by
        intro q h; simpa [hborig] using h
      have hb0 : Spec.Closure (quadrantMap p0) b := by
        apply hcl_orig
        exact r2_closure_mono (fun w (hw : Spec.OpenRect (r2Int 0) (r2Int 1) (r2Int 0) (r2Int 1) w) =>
          Or.inl ⟨hp0q, ⟨hw.1, hw.2.2.1⟩⟩)
          (r2_closure_openRect_of_le h01 h01 (r2_real_le_refl _) (r2_real_le_of_lt h01) (r2_real_le_refl _) (r2_real_le_of_lt h01))
      have hb1 : Spec.Closure (quadrantMap p1) b := by
        apply hcl_orig
        exact r2_closure_mono (fun w (hw : Spec.OpenRect (r2Int (-1)) (r2Int 0) (r2Int 0) (r2Int 1) w) =>
          Or.inr (Or.inl ⟨hp1q, ⟨hw.2.1, hw.2.2.1⟩⟩))
          (r2_closure_openRect_of_le hm10 h01 (r2_real_le_of_lt hm10) (r2_real_le_refl _) (r2_real_le_refl _) (r2_real_le_of_lt h01))
      have hb2 : Spec.Closure (quadrantMap p2) b := by
        apply hcl_orig
        exact r2_closure_mono (fun w (hw : Spec.OpenRect (r2Int (-1)) (r2Int 0) (r2Int (-1)) (r2Int 0) w) =>
          Or.inr (Or.inr (Or.inl ⟨hp2q, ⟨hw.2.1, hw.2.2.2⟩⟩)))
          (r2_closure_openRect_of_le hm10 hm10 (r2_real_le_of_lt hm10) (r2_real_le_refl _) (r2_real_le_of_lt hm10) (r2_real_le_refl _))
      rcases hf p0 ⟨Or.inl ⟨hp0q, hp0q⟩, hb0⟩ with ⟨i0, hi0, hc0⟩
      rcases hf p1 ⟨Or.inr (Or.inl ⟨hp1q, hp1q⟩), hb1⟩ with ⟨i1, hi1, hc1⟩
      rcases hf p2 ⟨Or.inr (Or.inr (Or.inl ⟨hp2q, hp2q⟩)), hb2⟩ with ⟨i2, hi2, hc2⟩
      have hqm_symm : ∀ {x y : Spec.Point}, quadrantMap x y → quadrantMap y x := fun {x y} h => by
        rcases h with ⟨a, c⟩ | ⟨a, c⟩ | ⟨a, c⟩ | ⟨a, c⟩
        · exact Or.inl ⟨c, a⟩
        · exact Or.inr (Or.inl ⟨c, a⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨c, a⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨c, a⟩))
      have hqm_trans : ∀ {x y z : Spec.Point}, quadrantMap x y → quadrantMap y z → quadrantMap x z := fun {x y z} hxy hyz => by
        rcases hxy with ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
        rcases hyz with ⟨b2, b3⟩ | ⟨b2, b3⟩ | ⟨b2, b3⟩ | ⟨b2, b3⟩
        · exact Or.inl ⟨a1, b3⟩
        · exact absurd ⟨a2, b2⟩ (hdisj _).1
        · exact absurd ⟨a2, b2⟩ (hdisj _).2.1
        · exact absurd ⟨a2, b2⟩ (hdisj _).2.2.1
        · exact absurd ⟨b2, a2⟩ (hdisj _).1
        · exact Or.inr (Or.inl ⟨a1, b3⟩)
        · exact absurd ⟨a2, b2⟩ (hdisj _).2.2.2.1
        · exact absurd ⟨a2, b2⟩ (hdisj _).2.2.2.2.1
        · exact absurd ⟨b2, a2⟩ (hdisj _).2.1
        · exact absurd ⟨b2, a2⟩ (hdisj _).2.2.2.1
        · exact Or.inr (Or.inr (Or.inl ⟨a1, b3⟩))
        · exact absurd ⟨a2, b2⟩ (hdisj _).2.2.2.2.2
        · exact absurd ⟨b2, a2⟩ (hdisj _).2.2.1
        · exact absurd ⟨b2, a2⟩ (hdisj _).2.2.2.2.1
        · exact absurd ⟨b2, a2⟩ (hdisj _).2.2.2.2.2
        · exact Or.inr (Or.inr (Or.inr ⟨a1, b3⟩))
      have hpair : i0 = i1 ∨ i0 = i2 ∨ i1 = i2 := by omega
      rcases hpair with h_01 | h_02 | h_12
      · rw [h_01] at hc0
        have hp01 := hqm_trans (hqm_symm hc0.1) hc1.1
        exact (quadrantMap_sub_of_quad0 hp0q p1).mp hp01 |> fun q => (hdisj p1).1 ⟨q, hp1q⟩
      · rw [h_02] at hc0
        have hp02 := hqm_trans (hqm_symm hc0.1) hc2.1
        exact (quadrantMap_sub_of_quad0 hp0q p2).mp hp02 |> fun q => (hdisj p2).2.1 ⟨q, hp2q⟩
      · rw [h_12] at hc1
        have hp12 := hqm_trans (hqm_symm hc1.1) hc2.1
        exact (quadrantMap_sub_of_quad1 hp1q p2).mp hp12 |> fun q => (hdisj p2).2.2.2.1 ⟨q, hp2q⟩
    rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases h1 with hz0_1 | hz2_1 <;> rcases h2 with hz0_2 | hz2_2
      · exact Or.inl ⟨hz0_1, hz0_2⟩
      · exfalso
        have hq0b := hcl_bounds0 (r2_closure_mono (fun w hw => (quadrantMap_sub_of_quad0 hz0_1 w).mp hw) hcl1)
        have hq2b := hcl_bounds2 (r2_closure_mono (fun w hw => (quadrantMap_sub_of_quad2 hz2_2 w).mp hw) hcl2)
        exact hOriginFalse (Prod.ext (hreal_eq hq2b.1 hq0b.1) (hreal_eq hq2b.2 hq0b.2))
      · exfalso
        have hq2b := hcl_bounds2 (r2_closure_mono (fun w hw => (quadrantMap_sub_of_quad2 hz2_1 w).mp hw) hcl1)
        have hq0b := hcl_bounds0 (r2_closure_mono (fun w hw => (quadrantMap_sub_of_quad0 hz0_2 w).mp hw) hcl2)
        exact hOriginFalse (Prod.ext (hreal_eq hq2b.1 hq0b.1) (hreal_eq hq2b.2 hq0b.2))
      · exact Or.inr (Or.inr (Or.inl ⟨hz2_1, hz2_2⟩))
    · rcases h1 with hz1_1 | hz3_1 <;> rcases h2 with hz1_2 | hz3_2
      · exact Or.inr (Or.inl ⟨hz1_1, hz1_2⟩)
      · exfalso
        have hq1b := hcl_bounds1 (r2_closure_mono (fun w hw => (quadrantMap_sub_of_quad1 hz1_1 w).mp hw) hcl1)
        have hq3b := hcl_bounds3 (r2_closure_mono (fun w hw => (quadrantMap_sub_of_quad3 hz3_2 w).mp hw) hcl2)
        exact hOriginFalse (Prod.ext (hreal_eq hq1b.1 hq3b.1) (hreal_eq hq3b.2 hq1b.2))
      · exfalso
        have hq3b := hcl_bounds3 (r2_closure_mono (fun w hw => (quadrantMap_sub_of_quad3 hz3_1 w).mp hw) hcl1)
        have hq1b := hcl_bounds1 (r2_closure_mono (fun w hw => (quadrantMap_sub_of_quad1 hz1_2 w).mp hw) hcl2)
        exact hOriginFalse (Prod.ext (hreal_eq hq1b.1 hq3b.1) (hreal_eq hq3b.2 hq1b.2))
      · exact Or.inr (Or.inr (Or.inr ⟨hz3_1, hz3_2⟩))
  · refine ⟨fun i => if i = 0 then (r2Int 1, r2Int 1) else (r2Int (-1), r2Int 1), ?_⟩
    intro z hz
    rcases hz with ⟨a | c, _⟩ | ⟨b | d, _⟩
    · exact ⟨0, by decide, Or.inl ⟨Or.inl ⟨(r2Int_lt_iff 0 1).mpr (by omega), (r2Int_lt_iff 0 1).mpr (by omega)⟩, Or.inl a⟩⟩
    · exact ⟨0, by decide, Or.inl ⟨Or.inl ⟨(r2Int_lt_iff 0 1).mpr (by omega), (r2Int_lt_iff 0 1).mpr (by omega)⟩, Or.inr c⟩⟩
    · exact ⟨1, by decide, Or.inr ⟨Or.inl ⟨(r2Int_lt_iff (-1) 0).mpr (by omega), (r2Int_lt_iff 0 1).mpr (by omega)⟩, Or.inl b⟩⟩
    · exact ⟨1, by decide, Or.inr ⟨Or.inl ⟨(r2Int_lt_iff (-1) 0).mpr (by omega), (r2Int_lt_iff 0 1).mpr (by omega)⟩, Or.inr d⟩⟩

/-!
## 7. 4-Color Sharpness (`brickK4Map`: Planar $K_4$ Realization Is NOT `ColorableWith 3`)
-/

theorem r2_not_lt_and_gt_int {x : Spec.Real} {a b : Int}
    (hxa : Spec.Real.lt x (r2Int a)) (hbx : Spec.Real.lt (r2Int b) x) (hab : a ≤ b) : False := by
  by_cases heq : a = b
  · subst heq; exact r2_real_lt_asymm hxa hbx
  · exact r2_real_lt_asymm (r2_real_lt_trans hbx hxa) ((r2Int_lt_iff a b).mpr (by omega))

def brk0 : Spec.Region := fun (x, y) =>
  Spec.Real.lt (r2Int 0) x ∧ Spec.Real.lt x (r2Int 3) ∧ Spec.Real.lt (r2Int 0) y ∧ Spec.Real.lt y (r2Int 1)

def brk1 : Spec.Region := fun (x, y) =>
  (Spec.Real.lt (r2Int 0) x ∧ Spec.Real.lt x (r2Int 1) ∧ Spec.Real.lt (r2Int 1) y ∧ Spec.Real.lt y (r2Int 3)) ∨
  (Spec.Real.lt (r2Int 0) x ∧ Spec.Real.lt x (r2Int 3) ∧ Spec.Real.lt (r2Int 2) y ∧ Spec.Real.lt y (r2Int 3))

def brk2 : Spec.Region := fun (x, y) =>
  Spec.Real.lt (r2Int 1) x ∧ Spec.Real.lt x (r2Int 2) ∧ Spec.Real.lt (r2Int 1) y ∧ Spec.Real.lt y (r2Int 2)

def brk3 : Spec.Region := fun (x, y) =>
  (Spec.Real.lt (r2Int 2) x ∧ Spec.Real.lt x (r2Int 4) ∧ Spec.Real.lt (r2Int 1) y ∧ Spec.Real.lt y (r2Int 2)) ∨
  (Spec.Real.lt (r2Int 3) x ∧ Spec.Real.lt x (r2Int 4) ∧ Spec.Real.lt (r2Int 0) y ∧ Spec.Real.lt y (r2Int 3))

def brickK4Map : Spec.Map := fun z1 z2 =>
  (brk0 z1 ∧ brk0 z2) ∨ (brk1 z1 ∧ brk1 z2) ∨ (brk2 z1 ∧ brk2 z2) ∨ (brk3 z1 ∧ brk3 z2)

theorem brk_pairwise_disjoint (z : Spec.Point) :
    ¬ (brk0 z ∧ brk1 z) ∧ ¬ (brk0 z ∧ brk2 z) ∧ ¬ (brk0 z ∧ brk3 z) ∧
    ¬ (brk1 z ∧ brk2 z) ∧ ¬ (brk1 z ∧ brk3 z) ∧ ¬ (brk2 z ∧ brk3 z) := by
  rcases z with ⟨x, y⟩
  unfold brk0 brk1 brk2 brk3
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨h0, h1a | h1b⟩
    · exact r2_not_lt_and_gt_int h0.2.2.2 h1a.2.2.1 (by omega)
    · exact r2_not_lt_and_gt_int h0.2.2.2 h1b.2.2.1 (by omega)
  · rintro ⟨h0, h2⟩
    exact r2_not_lt_and_gt_int h0.2.2.2 h2.2.2.1 (by omega)
  · rintro ⟨h0, h3a | h3b⟩
    · exact r2_not_lt_and_gt_int h0.2.2.2 h3a.2.2.1 (by omega)
    · exact r2_not_lt_and_gt_int h0.2.1 h3b.1 (by omega)
  · rintro ⟨h1a | h1b, h2⟩
    · exact r2_not_lt_and_gt_int h1a.2.1 h2.1 (by omega)
    · exact r2_not_lt_and_gt_int h2.2.2.2 h1b.2.2.1 (by omega)
  · rintro ⟨h1a | h1b, h3a | h3b⟩
    · exact r2_not_lt_and_gt_int h1a.2.1 h3a.1 (by omega)
    · exact r2_not_lt_and_gt_int h1a.2.1 h3b.1 (by omega)
    · exact r2_not_lt_and_gt_int h3a.2.2.2 h1b.2.2.1 (by omega)
    · exact r2_not_lt_and_gt_int h1b.2.1 h3b.1 (by omega)
  · rintro ⟨h2, h3a | h3b⟩
    · exact r2_not_lt_and_gt_int h2.2.1 h3a.1 (by omega)
    · exact r2_not_lt_and_gt_int h2.2.1 h3b.1 (by omega)

theorem brickK4Map_sub_0 {z : Spec.Point} (hz : brk0 z) : ∀ w, brickK4Map z w ↔ brk0 w := fun w =>
  ⟨fun h => by
    have hdisj := brk_pairwise_disjoint z
    rcases h with ⟨_, w0⟩ | ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨h3, _⟩
    · exact w0
    · exact absurd ⟨hz, h1⟩ hdisj.1
    · exact absurd ⟨hz, h2⟩ hdisj.2.1
    · exact absurd ⟨hz, h3⟩ hdisj.2.2.1, fun w0 => Or.inl ⟨hz, w0⟩⟩

theorem brickK4Map_sub_1 {z : Spec.Point} (hz : brk1 z) : ∀ w, brickK4Map z w ↔ brk1 w := fun w =>
  ⟨fun h => by
    have hdisj := brk_pairwise_disjoint z
    rcases h with ⟨h0, _⟩ | ⟨_, w1⟩ | ⟨h2, _⟩ | ⟨h3, _⟩
    · exact absurd ⟨h0, hz⟩ hdisj.1
    · exact w1
    · exact absurd ⟨hz, h2⟩ hdisj.2.2.2.1
    · exact absurd ⟨hz, h3⟩ hdisj.2.2.2.2.1, fun w1 => Or.inr (Or.inl ⟨hz, w1⟩)⟩

theorem brickK4Map_sub_2 {z : Spec.Point} (hz : brk2 z) : ∀ w, brickK4Map z w ↔ brk2 w := fun w =>
  ⟨fun h => by
    have hdisj := brk_pairwise_disjoint z
    rcases h with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨_, w2⟩ | ⟨h3, _⟩
    · exact absurd ⟨h0, hz⟩ hdisj.2.1
    · exact absurd ⟨h1, hz⟩ hdisj.2.2.2.1
    · exact w2
    · exact absurd ⟨hz, h3⟩ hdisj.2.2.2.2.2, fun w2 => Or.inr (Or.inr (Or.inl ⟨hz, w2⟩))⟩

theorem brickK4Map_sub_3 {z : Spec.Point} (hz : brk3 z) : ∀ w, brickK4Map z w ↔ brk3 w := fun w =>
  ⟨fun h => by
    have hdisj := brk_pairwise_disjoint z
    rcases h with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨_, w3⟩
    · exact absurd ⟨h0, hz⟩ hdisj.2.2.1
    · exact absurd ⟨h1, hz⟩ hdisj.2.2.2.2.1
    · exact absurd ⟨h2, hz⟩ hdisj.2.2.2.2.2
    · exact w3, fun w3 => Or.inr (Or.inr (Or.inr ⟨hz, w3⟩))⟩

/-- **Check 7a (`brickK4Map_simple`):** The 4-brick planar configuration forms a valid `Spec.SimpleMap`. -/
theorem brickK4Map_simple : Spec.SimpleMap brickK4Map := by
  have hdisj := brk_pairwise_disjoint
  have hbrk0_eq : brk0 = Spec.OpenRect (r2Int 0) (r2Int 3) (r2Int 0) (r2Int 1) :=
    funext fun ⟨_, _⟩ => rfl
  have hbrk2_eq : brk2 = Spec.OpenRect (r2Int 1) (r2Int 2) (r2Int 1) (r2Int 2) :=
    funext fun ⟨_, _⟩ => rfl
  have hOpen0 : Spec.IsOpen brk0 := hbrk0_eq ▸ r2_openRect_isOpen (r2Int 0) (r2Int 3) (r2Int 0) (r2Int 1)
  have hOpen1 : Spec.IsOpen brk1 := by
    exact r2_isOpen_union (r2_openRect_isOpen (r2Int 0) (r2Int 1) (r2Int 1) (r2Int 3))
      (r2_openRect_isOpen (r2Int 0) (r2Int 3) (r2Int 2) (r2Int 3))
  have hOpen2 : Spec.IsOpen brk2 := hbrk2_eq ▸ r2_openRect_isOpen (r2Int 1) (r2Int 2) (r2Int 1) (r2Int 2)
  have hOpen3 : Spec.IsOpen brk3 := by
    exact r2_isOpen_union (r2_openRect_isOpen (r2Int 2) (r2Int 4) (r2Int 1) (r2Int 2))
      (r2_openRect_isOpen (r2Int 3) (r2Int 4) (r2Int 0) (r2Int 3))
  have hConn0 : Spec.IsConnected brk0 := hbrk0_eq ▸ r2_openRect_isConnected (r2Int 0) (r2Int 3) (r2Int 0) (r2Int 1)
  have hConn1 : Spec.IsConnected brk1 := by
    refine r2_isConnected_union (r2_openRect_isConnected _ _ _ _) (r2_openRect_isConnected _ _ _ _)
      ⟨(r2Half 1, r2Half 5),
        ⟨r2Int_lt_half 0 1 (by omega), r2Half_lt_int 1 1 (by omega), r2Int_lt_half 1 5 (by omega), r2Half_lt_int 5 3 (by omega)⟩,
        ⟨r2Int_lt_half 0 1 (by omega), r2Half_lt_int 1 3 (by omega), r2Int_lt_half 2 5 (by omega), r2Half_lt_int 5 3 (by omega)⟩⟩
  have hConn2 : Spec.IsConnected brk2 := hbrk2_eq ▸ r2_openRect_isConnected (r2Int 1) (r2Int 2) (r2Int 1) (r2Int 2)
  have hConn3 : Spec.IsConnected brk3 := by
    refine r2_isConnected_union (r2_openRect_isConnected _ _ _ _) (r2_openRect_isConnected _ _ _ _)
      ⟨(r2Half 7, r2Half 3),
        ⟨r2Int_lt_half 2 7 (by omega), r2Half_lt_int 7 4 (by omega), r2Int_lt_half 1 3 (by omega), r2Half_lt_int 3 2 (by omega)⟩,
        ⟨r2Int_lt_half 3 7 (by omega), r2Half_lt_int 7 4 (by omega), r2Int_lt_half 0 3 (by omega), r2Half_lt_int 3 3 (by omega)⟩⟩
  refine { symm := ?_, trans := ?_, isOpen := ?_, isConnected := ?_ }
  · intro z1 z2 h
    rcases h with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
    · exact Or.inl ⟨b, a⟩
    · exact Or.inr (Or.inl ⟨b, a⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨b, a⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨b, a⟩))
  · intro z1 z2 z3 h12 h23
    rcases h12 with ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
    rcases h23 with ⟨b2, b3⟩ | ⟨b2, b3⟩ | ⟨b2, b3⟩ | ⟨b2, b3⟩
    · exact Or.inl ⟨a1, b3⟩
    · exact absurd ⟨a2, b2⟩ (hdisj z2).1
    · exact absurd ⟨a2, b2⟩ (hdisj z2).2.1
    · exact absurd ⟨a2, b2⟩ (hdisj z2).2.2.1
    · exact absurd ⟨b2, a2⟩ (hdisj z2).1
    · exact Or.inr (Or.inl ⟨a1, b3⟩)
    · exact absurd ⟨a2, b2⟩ (hdisj z2).2.2.2.1
    · exact absurd ⟨a2, b2⟩ (hdisj z2).2.2.2.2.1
    · exact absurd ⟨b2, a2⟩ (hdisj z2).2.1
    · exact absurd ⟨b2, a2⟩ (hdisj z2).2.2.2.1
    · exact Or.inr (Or.inr (Or.inl ⟨a1, b3⟩))
    · exact absurd ⟨a2, b2⟩ (hdisj z2).2.2.2.2.2
    · exact absurd ⟨b2, a2⟩ (hdisj z2).2.2.1
    · exact absurd ⟨b2, a2⟩ (hdisj z2).2.2.2.2.1
    · exact absurd ⟨b2, a2⟩ (hdisj z2).2.2.2.2.2
    · exact Or.inr (Or.inr (Or.inr ⟨a1, b3⟩))
  · intro z
    by_cases hz0 : brk0 z
    · simpa only [funext fun w => propext (brickK4Map_sub_0 hz0 w)] using hOpen0
    · by_cases hz1 : brk1 z
      · simpa only [funext fun w => propext (brickK4Map_sub_1 hz1 w)] using hOpen1
      · by_cases hz2 : brk2 z
        · simpa only [funext fun w => propext (brickK4Map_sub_2 hz2 w)] using hOpen2
        · by_cases hz3 : brk3 z
          · simpa only [funext fun w => propext (brickK4Map_sub_3 hz3 w)] using hOpen3
          · intro w hw
            rcases hw with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨h3, _⟩
            · exact absurd h0 hz0
            · exact absurd h1 hz1
            · exact absurd h2 hz2
            · exact absurd h3 hz3
  · intro z
    by_cases hz0 : brk0 z
    · simpa only [funext fun w => propext (brickK4Map_sub_0 hz0 w)] using hConn0
    · by_cases hz1 : brk1 z
      · simpa only [funext fun w => propext (brickK4Map_sub_1 hz1 w)] using hConn1
      · by_cases hz2 : brk2 z
        · simpa only [funext fun w => propext (brickK4Map_sub_2 hz2 w)] using hConn2
        · by_cases hz3 : brk3 z
          · simpa only [funext fun w => propext (brickK4Map_sub_3 hz3 w)] using hConn3
          · intro _ _ _ _ _ ⟨w, hw, _⟩
            rcases hw with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨h3, _⟩
            · exact absurd h0 hz0
            · exact absurd h1 hz1
            · exact absurd h2 hz2
            · exact absurd h3 hz3

/-- **Check 7b (`brickK4Map_not_colorable3`):** The 4-brick planar configuration requires all 4 colors. -/
theorem brickK4Map_not_colorable3 : ¬ Spec.ColorableWith 3 brickK4Map := by
  rintro ⟨k, hkMap, f, hf⟩
  let bp0 : Spec.Point := (r2Half 1, r2Half 1)
  let bp1 : Spec.Point := (r2Half 1, r2Half 3)
  let bp2 : Spec.Point := (r2Half 3, r2Half 3)
  let bp3 : Spec.Point := (r2Half 5, r2Half 3)
  have hbp0 : brk0 bp0 := ⟨r2Int_lt_half 0 1 (by omega), r2Half_lt_int 1 3 (by omega), r2Int_lt_half 0 1 (by omega), r2Half_lt_int 1 1 (by omega)⟩
  have hbp1 : brk1 bp1 := Or.inl ⟨r2Int_lt_half 0 1 (by omega), r2Half_lt_int 1 1 (by omega), r2Int_lt_half 1 3 (by omega), r2Half_lt_int 3 3 (by omega)⟩
  have hbp2 : brk2 bp2 := ⟨r2Int_lt_half 1 3 (by omega), r2Half_lt_int 3 2 (by omega), r2Int_lt_half 1 3 (by omega), r2Half_lt_int 3 2 (by omega)⟩
  have hbp3 : brk3 bp3 := Or.inl ⟨r2Int_lt_half 2 5 (by omega), r2Half_lt_int 5 4 (by omega), r2Int_lt_half 1 3 (by omega), r2Half_lt_int 3 2 (by omega)⟩
  have h01 : Spec.Real.lt (r2Int 0) (r2Int 1) := (r2Int_lt_iff 0 1).mpr (by omega)
  have h03 : Spec.Real.lt (r2Int 0) (r2Int 3) := (r2Int_lt_iff 0 3).mpr (by omega)
  have h12 : Spec.Real.lt (r2Int 1) (r2Int 2) := (r2Int_lt_iff 1 2).mpr (by omega)
  have h13 : Spec.Real.lt (r2Int 1) (r2Int 3) := (r2Int_lt_iff 1 3).mpr (by omega)
  have h23 : Spec.Real.lt (r2Int 2) (r2Int 3) := (r2Int_lt_iff 2 3).mpr (by omega)
  have h24 : Spec.Real.lt (r2Int 2) (r2Int 4) := (r2Int_lt_iff 2 4).mpr (by omega)
  have hcl_brk0 : ∀ px py, r2RealLe (r2Int 0) px → r2RealLe px (r2Int 3) → r2RealLe (r2Int 0) py → r2RealLe py (r2Int 1) →
      Spec.Closure (brickK4Map bp0) (px, py) := fun px py hx1 hx2 hy1 hy2 =>
    r2_closure_mono (fun w hw => (brickK4Map_sub_0 hbp0 w).mpr hw)
      (r2_closure_openRect_of_le h03 h01 hx1 hx2 hy1 hy2)
  have hcl_brk1a : ∀ px py, r2RealLe (r2Int 0) px → r2RealLe px (r2Int 1) → r2RealLe (r2Int 1) py → r2RealLe py (r2Int 3) →
      Spec.Closure (brickK4Map bp1) (px, py) := fun px py hx1 hx2 hy1 hy2 =>
    r2_closure_mono (fun w hw => (brickK4Map_sub_1 hbp1 w).mpr (Or.inl hw))
      (r2_closure_openRect_of_le h01 h13 hx1 hx2 hy1 hy2)
  have hcl_brk1b : ∀ px py, r2RealLe (r2Int 0) px → r2RealLe px (r2Int 3) → r2RealLe (r2Int 2) py → r2RealLe py (r2Int 3) →
      Spec.Closure (brickK4Map bp1) (px, py) := fun px py hx1 hx2 hy1 hy2 =>
    r2_closure_mono (fun w hw => (brickK4Map_sub_1 hbp1 w).mpr (Or.inr hw))
      (r2_closure_openRect_of_le h03 h23 hx1 hx2 hy1 hy2)
  have hcl_brk2 : ∀ px py, r2RealLe (r2Int 1) px → r2RealLe px (r2Int 2) → r2RealLe (r2Int 1) py → r2RealLe py (r2Int 2) →
      Spec.Closure (brickK4Map bp2) (px, py) := fun px py hx1 hx2 hy1 hy2 =>
    r2_closure_mono (fun w hw => (brickK4Map_sub_2 hbp2 w).mpr hw)
      (r2_closure_openRect_of_le h12 h12 hx1 hx2 hy1 hy2)
  have hcl_brk3a : ∀ px py, r2RealLe (r2Int 2) px → r2RealLe px (r2Int 4) → r2RealLe (r2Int 1) py → r2RealLe py (r2Int 2) →
      Spec.Closure (brickK4Map bp3) (px, py) := fun px py hx1 hx2 hy1 hy2 =>
    r2_closure_mono (fun w hw => (brickK4Map_sub_3 hbp3 w).mpr (Or.inl hw))
      (r2_closure_openRect_of_le h24 h12 hx1 hx2 hy1 hy2)
  have hNotCl : ∀ {z : Spec.Point} {R : Spec.Region} {b : Spec.Point} {x1 x2 y1 y2 : Spec.Real},
      (∀ w, brickK4Map z w ↔ R w) → Spec.OpenRect x1 x2 y1 y2 b → (∀ w, Spec.OpenRect x1 x2 y1 y2 w → ¬ R w) →
      Spec.Closure (brickK4Map z) b → False := fun hsub hb hdisj hcl =>
    r2_not_closure_of_openRect hb (fun w hw hzw => hdisj w hw ((hsub w).mp hzw)) hcl
  have hadj01 : Spec.Adjacent brickK4Map bp0 bp1 := by
    let b : Spec.Point := (r2Half 1, r2Int 1)
    have hb0 : Spec.Closure (brickK4Map bp0) b := hcl_brk0 _ _
      (r2_real_le_of_lt (r2Int_lt_half 0 1 (by omega))) (r2_real_le_of_lt (r2Half_lt_int 1 3 (by omega)))
      (r2_real_le_of_lt h01) (r2_real_le_refl _)
    have hb1 : Spec.Closure (brickK4Map bp1) b := hcl_brk1a _ _
      (r2_real_le_of_lt (r2Int_lt_half 0 1 (by omega))) (r2_real_le_of_lt (r2Half_lt_int 1 1 (by omega)))
      (r2_real_le_refl _) (r2_real_le_of_lt h13)
    have hbU : Spec.OpenRect (r2Int 0) (r2Int 1) (r2Int 0) (r2Int 2) b :=
      ⟨r2Int_lt_half 0 1 (by omega), r2Half_lt_int 1 1 (by omega), h01, h12⟩
    refine ⟨b, ⟨fun i => if i = 0 then bp0 else bp1, fun z ⟨hzz, hclz⟩ => ?_⟩, hb0, hb1⟩
    rcases hzz with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨h3, _⟩
    · exact ⟨0, by decide, (brickK4Map_sub_0 hbp0 z).mpr h0, hb0⟩
    · exact ⟨1, by decide, (brickK4Map_sub_1 hbp1 z).mpr h1, hb1⟩
    · exact absurd hclz (hNotCl (brickK4Map_sub_2 h2) hbU fun _ hw hr => r2_not_lt_and_gt_int hw.2.1 hr.1 (by omega))
    · exact absurd hclz (hNotCl (brickK4Map_sub_3 h3) hbU fun _ hw hr => by
        rcases hr with hr | hr <;> exact r2_not_lt_and_gt_int hw.2.1 hr.1 (by omega))
  have hadj02 : Spec.Adjacent brickK4Map bp0 bp2 := by
    let b : Spec.Point := (r2Half 3, r2Int 1)
    have hb0 : Spec.Closure (brickK4Map bp0) b := hcl_brk0 _ _
      (r2_real_le_of_lt (r2Int_lt_half 0 3 (by omega))) (r2_real_le_of_lt (r2Half_lt_int 3 3 (by omega)))
      (r2_real_le_of_lt h01) (r2_real_le_refl _)
    have hb2 : Spec.Closure (brickK4Map bp2) b := hcl_brk2 _ _
      (r2_real_le_of_lt (r2Int_lt_half 1 3 (by omega))) (r2_real_le_of_lt (r2Half_lt_int 3 2 (by omega)))
      (r2_real_le_refl _) (r2_real_le_of_lt h12)
    have hbU : Spec.OpenRect (r2Int 1) (r2Int 2) (r2Int 0) (r2Int 2) b :=
      ⟨r2Int_lt_half 1 3 (by omega), r2Half_lt_int 3 2 (by omega), h01, h12⟩
    refine ⟨b, ⟨fun i => if i = 0 then bp0 else bp2, fun z ⟨hzz, hclz⟩ => ?_⟩, hb0, hb2⟩
    rcases hzz with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨h3, _⟩
    · exact ⟨0, by decide, (brickK4Map_sub_0 hbp0 z).mpr h0, hb0⟩
    · exact absurd hclz (hNotCl (brickK4Map_sub_1 h1) hbU fun _ hw hr => by
        rcases hr with hr | hr
        · exact r2_not_lt_and_gt_int hr.2.1 hw.1 (by omega)
        · exact r2_not_lt_and_gt_int hw.2.2.2 hr.2.2.1 (by omega))
    · exact ⟨1, by decide, (brickK4Map_sub_2 hbp2 z).mpr h2, hb2⟩
    · exact absurd hclz (hNotCl (brickK4Map_sub_3 h3) hbU fun _ hw hr => by
        rcases hr with hr | hr <;> exact r2_not_lt_and_gt_int hw.2.1 hr.1 (by omega))
  have hadj03 : Spec.Adjacent brickK4Map bp0 bp3 := by
    let b : Spec.Point := (r2Half 5, r2Int 1)
    have hb0 : Spec.Closure (brickK4Map bp0) b := hcl_brk0 _ _
      (r2_real_le_of_lt (r2Int_lt_half 0 5 (by omega))) (r2_real_le_of_lt (r2Half_lt_int 5 3 (by omega)))
      (r2_real_le_of_lt h01) (r2_real_le_refl _)
    have hb3 : Spec.Closure (brickK4Map bp3) b := hcl_brk3a _ _
      (r2_real_le_of_lt (r2Int_lt_half 2 5 (by omega))) (r2_real_le_of_lt (r2Half_lt_int 5 4 (by omega)))
      (r2_real_le_refl _) (r2_real_le_of_lt h12)
    have hbU : Spec.OpenRect (r2Int 2) (r2Int 3) (r2Int 0) (r2Int 2) b :=
      ⟨r2Int_lt_half 2 5 (by omega), r2Half_lt_int 5 3 (by omega), h01, h12⟩
    refine ⟨b, ⟨fun i => if i = 0 then bp0 else bp3, fun z ⟨hzz, hclz⟩ => ?_⟩, hb0, hb3⟩
    rcases hzz with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨h3, _⟩
    · exact ⟨0, by decide, (brickK4Map_sub_0 hbp0 z).mpr h0, hb0⟩
    · exact absurd hclz (hNotCl (brickK4Map_sub_1 h1) hbU fun _ hw hr => by
        rcases hr with hr | hr
        · exact r2_not_lt_and_gt_int hr.2.1 hw.1 (by omega)
        · exact r2_not_lt_and_gt_int hw.2.2.2 hr.2.2.1 (by omega))
    · exact absurd hclz (hNotCl (brickK4Map_sub_2 h2) hbU fun _ hw hr => r2_not_lt_and_gt_int hr.2.1 hw.1 (by omega))
    · exact ⟨1, by decide, (brickK4Map_sub_3 hbp3 z).mpr h3, hb3⟩
  have hadj12 : Spec.Adjacent brickK4Map bp1 bp2 := by
    let b : Spec.Point := (r2Half 3, r2Int 2)
    have hb1 : Spec.Closure (brickK4Map bp1) b := hcl_brk1b _ _
      (r2_real_le_of_lt (r2Int_lt_half 0 3 (by omega))) (r2_real_le_of_lt (r2Half_lt_int 3 3 (by omega)))
      (r2_real_le_refl _) (r2_real_le_of_lt h23)
    have hb2 : Spec.Closure (brickK4Map bp2) b := hcl_brk2 _ _
      (r2_real_le_of_lt (r2Int_lt_half 1 3 (by omega))) (r2_real_le_of_lt (r2Half_lt_int 3 2 (by omega)))
      (r2_real_le_of_lt h12) (r2_real_le_refl _)
    have hbU : Spec.OpenRect (r2Int 1) (r2Int 2) (r2Int 1) (r2Int 3) b :=
      ⟨r2Int_lt_half 1 3 (by omega), r2Half_lt_int 3 2 (by omega), h12, h23⟩
    refine ⟨b, ⟨fun i => if i = 0 then bp1 else bp2, fun z ⟨hzz, hclz⟩ => ?_⟩, hb1, hb2⟩
    rcases hzz with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨h3, _⟩
    · exact absurd hclz (hNotCl (brickK4Map_sub_0 h0) hbU fun _ hw hr => r2_not_lt_and_gt_int hr.2.2.2 hw.2.2.1 (by omega))
    · exact ⟨0, by decide, (brickK4Map_sub_1 hbp1 z).mpr h1, hb1⟩
    · exact ⟨1, by decide, (brickK4Map_sub_2 hbp2 z).mpr h2, hb2⟩
    · exact absurd hclz (hNotCl (brickK4Map_sub_3 h3) hbU fun _ hw hr => by
        rcases hr with hr | hr <;> exact r2_not_lt_and_gt_int hw.2.1 hr.1 (by omega))
  have hadj13 : Spec.Adjacent brickK4Map bp1 bp3 := by
    let b : Spec.Point := (r2Half 5, r2Int 2)
    have hb1 : Spec.Closure (brickK4Map bp1) b := hcl_brk1b _ _
      (r2_real_le_of_lt (r2Int_lt_half 0 5 (by omega))) (r2_real_le_of_lt (r2Half_lt_int 5 3 (by omega)))
      (r2_real_le_refl _) (r2_real_le_of_lt h23)
    have hb3 : Spec.Closure (brickK4Map bp3) b := hcl_brk3a _ _
      (r2_real_le_of_lt (r2Int_lt_half 2 5 (by omega))) (r2_real_le_of_lt (r2Half_lt_int 5 4 (by omega)))
      (r2_real_le_of_lt h12) (r2_real_le_refl _)
    have hbU : Spec.OpenRect (r2Int 2) (r2Int 3) (r2Int 1) (r2Int 3) b :=
      ⟨r2Int_lt_half 2 5 (by omega), r2Half_lt_int 5 3 (by omega), h12, h23⟩
    refine ⟨b, ⟨fun i => if i = 0 then bp1 else bp3, fun z ⟨hzz, hclz⟩ => ?_⟩, hb1, hb3⟩
    rcases hzz with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨h3, _⟩
    · exact absurd hclz (hNotCl (brickK4Map_sub_0 h0) hbU fun _ hw hr => r2_not_lt_and_gt_int hr.2.2.2 hw.2.2.1 (by omega))
    · exact ⟨0, by decide, (brickK4Map_sub_1 hbp1 z).mpr h1, hb1⟩
    · exact absurd hclz (hNotCl (brickK4Map_sub_2 h2) hbU fun _ hw hr => r2_not_lt_and_gt_int hr.2.1 hw.1 (by omega))
    · exact ⟨1, by decide, (brickK4Map_sub_3 hbp3 z).mpr h3, hb3⟩
  have hadj23 : Spec.Adjacent brickK4Map bp2 bp3 := by
    let b : Spec.Point := (r2Int 2, r2Half 3)
    have hb2 : Spec.Closure (brickK4Map bp2) b := hcl_brk2 _ _
      (r2_real_le_of_lt h12) (r2_real_le_refl _)
      (r2_real_le_of_lt (r2Int_lt_half 1 3 (by omega))) (r2_real_le_of_lt (r2Half_lt_int 3 2 (by omega)))
    have hb3 : Spec.Closure (brickK4Map bp3) b := hcl_brk3a _ _
      (r2_real_le_refl _) (r2_real_le_of_lt h24)
      (r2_real_le_of_lt (r2Int_lt_half 1 3 (by omega))) (r2_real_le_of_lt (r2Half_lt_int 3 2 (by omega)))
    have hbU : Spec.OpenRect (r2Int 1) (r2Int 3) (r2Int 1) (r2Int 2) b :=
      ⟨h12, h23, r2Int_lt_half 1 3 (by omega), r2Half_lt_int 3 2 (by omega)⟩
    refine ⟨b, ⟨fun i => if i = 0 then bp2 else bp3, fun z ⟨hzz, hclz⟩ => ?_⟩, hb2, hb3⟩
    rcases hzz with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨h3, _⟩
    · exact absurd hclz (hNotCl (brickK4Map_sub_0 h0) hbU fun _ hw hr => r2_not_lt_and_gt_int hr.2.2.2 hw.2.2.1 (by omega))
    · exact absurd hclz (hNotCl (brickK4Map_sub_1 h1) hbU fun _ hw hr => by
        rcases hr with hr | hr
        · exact r2_not_lt_and_gt_int hr.2.1 hw.1 (by omega)
        · exact r2_not_lt_and_gt_int hw.2.2.2 hr.2.2.1 (by omega))
    · exact ⟨0, by decide, (brickK4Map_sub_2 hbp2 z).mpr h2, hb2⟩
    · exact ⟨1, by decide, (brickK4Map_sub_3 hbp3 z).mpr h3, hb3⟩
  rcases hf bp0 (hkMap.covers bp0 bp0 (Or.inl ⟨hbp0, hbp0⟩)) with ⟨c0, hc0, hk0⟩
  rcases hf bp1 (hkMap.covers bp1 bp1 (Or.inr (Or.inl ⟨hbp1, hbp1⟩))) with ⟨c1, hc1, hk1⟩
  rcases hf bp2 (hkMap.covers bp2 bp2 (Or.inr (Or.inr (Or.inl ⟨hbp2, hbp2⟩)))) with ⟨c2, hc2, hk2⟩
  rcases hf bp3 (hkMap.covers bp3 bp3 (Or.inr (Or.inr (Or.inr ⟨hbp3, hbp3⟩)))) with ⟨c3, hc3, hk3⟩
  have hdisj := brk_pairwise_disjoint
  have hadj_symm : ∀ {x y : Spec.Point}, Spec.Adjacent brickK4Map x y → Spec.Adjacent brickK4Map y x :=
    fun ⟨z, hz, h1, h2⟩ => ⟨z, hz, h2, h1⟩
  have hc_ne : ∀ {ci cj : Nat} {pi pj : Spec.Point},
      k (f ci) pi → k (f cj) pj → Spec.Adjacent brickK4Map pi pj → ¬ brickK4Map pi pj → ci ≠ cj :=
    fun hki hkj hadj hne heq => by
      subst heq
      exact hne (hkMap.proper_adj _ _ (hkMap.trans _ _ _ (hkMap.symm _ _ hki) hkj) hadj)
  exact pigeonhole_4_in_3 c0 c1 c2 c3 hc0 hc1 hc2 hc3
    (hc_ne hk1 hk0 (hadj_symm hadj01) fun hm => (hdisj bp0).1 ⟨hbp0, (brickK4Map_sub_1 hbp1 bp0).mp hm⟩)
    (hc_ne hk2 hk0 (hadj_symm hadj02) fun hm => (hdisj bp0).2.1 ⟨hbp0, (brickK4Map_sub_2 hbp2 bp0).mp hm⟩)
    (hc_ne hk3 hk0 (hadj_symm hadj03) fun hm => (hdisj bp0).2.2.1 ⟨hbp0, (brickK4Map_sub_3 hbp3 bp0).mp hm⟩)
    (hc_ne hk2 hk1 (hadj_symm hadj12) fun hm => (hdisj bp1).2.2.2.1 ⟨hbp1, (brickK4Map_sub_2 hbp2 bp1).mp hm⟩)
    (hc_ne hk3 hk1 (hadj_symm hadj13) fun hm => (hdisj bp1).2.2.2.2.1 ⟨hbp1, (brickK4Map_sub_3 hbp3 bp1).mp hm⟩)
    (hc_ne hk3 hk2 (hadj_symm hadj23) fun hm => (hdisj bp2).2.2.2.2.2 ⟨hbp2, (brickK4Map_sub_3 hbp3 bp2).mp hm⟩)

/-!
## 8. Infinite-Region Witness (`stripMap`: `Spec.SimpleMap` Is Not Bounded by Any `AtMostRegions n`)
-/

def stripRegion (k : Int) : Spec.Region :=
  fun (x, _) => Spec.Real.lt (r2Int k) x ∧ Spec.Real.lt x (r2Int (k + 1))

def stripMap : Spec.Map :=
  fun z1 z2 => ∃ k : Int, stripRegion k z1 ∧ stripRegion k z2

theorem stripRegion_disjoint {k1 k2 : Int} {z : Spec.Point}
    (h1 : stripRegion k1 z) (h2 : stripRegion k2 z) : k1 = k2 := by
  have h12 : k1 < k2 + 1 := (r2Int_lt_iff k1 (k2 + 1)).mp (r2_real_lt_trans h1.1 h2.2)
  have h21 : k2 < k1 + 1 := (r2Int_lt_iff k2 (k1 + 1)).mp (r2_real_lt_trans h2.1 h1.2)
  omega

theorem stripMap_sub {k : Int} {z : Spec.Point} (hz : stripRegion k z) :
    ∀ w, stripMap z w ↔ stripRegion k w := fun _ =>
  ⟨fun ⟨_, hk1, hk2⟩ => stripRegion_disjoint hz hk1 ▸ hk2, fun hw => ⟨k, hz, hw⟩⟩

theorem stripRegion_isOpen (k : Int) : Spec.IsOpen (stripRegion k) := by
  rintro ⟨x, y⟩ ⟨hx1, hx2⟩
  obtain ⟨y1, hy1⟩ := r2_real_exists_lt y
  obtain ⟨y2, hy2⟩ := r2_real_exists_gt y
  exact ⟨r2Int k, r2Int (k + 1), y1, y2, ⟨hx1, hx2, hy1, hy2⟩, fun _ hw => ⟨hw.1, hw.2.1⟩⟩

theorem stripRegion_isConnected (k : Int) : Spec.IsConnected (stripRegion k) := by
  apply r2_isConnected_of_openRect_pair
  rintro ⟨x1, y1⟩ ⟨x2, y2⟩ ⟨hx1a, hx1b⟩ ⟨hx2a, hx2b⟩
  obtain ⟨ya1, hya1⟩ := r2_real_exists_lt y1
  obtain ⟨ya2, hya2⟩ := r2_real_exists_lt y2
  obtain ⟨yb1, hyb1⟩ := r2_real_exists_gt y1
  obtain ⟨yb2, hyb2⟩ := r2_real_exists_gt y2
  let ya := r2RealMin ya1 ya2
  let yb := r2RealMax yb1 yb2
  refine ⟨r2Int k, r2Int (k + 1), ya, yb,
    ⟨hx1a, hx1b, r2_real_lt_of_le_of_lt (r2_real_min_le_left _ _) hya1,
      r2_real_lt_of_lt_of_le hyb1 (r2_real_le_max_left _ _)⟩,
    ⟨hx2a, hx2b, r2_real_lt_of_le_of_lt (r2_real_min_le_right _ _) hya2,
      r2_real_lt_of_lt_of_le hyb2 (r2_real_le_max_right _ _)⟩,
    fun _ hw => ⟨hw.1, hw.2.1⟩⟩

/-- **Check 8a (`stripMap_simple`):** Countably many open unbounded vertical strips form a `Spec.SimpleMap`. -/
theorem stripMap_simple : Spec.SimpleMap stripMap where
  symm _ _ := fun ⟨k, h1, h2⟩ => ⟨k, h2, h1⟩
  trans _ _ _ := fun ⟨k1, h1a, h1b⟩ ⟨k2, h2a, h2b⟩ =>
    ⟨k1, h1a, (stripRegion_disjoint h1b h2a) ▸ h2b⟩
  isOpen z w := fun ⟨k, hkz, hkw⟩ => by
    rcases stripRegion_isOpen k w hkw with ⟨x1, x2, y1, y2, hR, hsub⟩
    exact ⟨x1, x2, y1, y2, hR, fun u hu => ⟨k, hkz, hsub u hu⟩⟩
  isConnected z := by
    rcases Classical.em (∃ k : Int, stripRegion k z) with ⟨k, hkz⟩ | hno
    · have hEq : stripMap z = stripRegion k := funext fun w => propext (stripMap_sub hkz w)
      rw [hEq]
      exact stripRegion_isConnected k
    · intro _ _ _ _ _ ⟨w, hw, _⟩
      rcases hw with ⟨k, hkz, _⟩
      exact absurd ⟨k, hkz⟩ hno

private theorem fin_succ_not_inj :
    ∀ (n : Nat) (g : Fin (n + 1) → Fin n), (∀ a b, g a = g b → a = b) → False
  | 0, g, _ => Fin.elim0 (g ⟨0, Nat.zero_lt_one⟩)
  | n + 1, g, hinj => by
    rcases Classical.em (∃ x0 : Fin (n + 2), (g x0).val = n) with ⟨x0, hx0⟩ | hno
    · let skip : Fin (n + 1) → Fin (n + 2) := fun i =>
        ⟨if i.val < x0.val then i.val else i.val + 1, by split <;> omega⟩
      have hskip_ne : ∀ i : Fin (n + 1), skip i ≠ x0 := by
        intro i heq
        have hv := congrArg Fin.val heq
        dsimp only [skip] at hv
        split at hv <;> omega
      have hskip_inj : ∀ a b : Fin (n + 1), skip a = skip b → a = b := by
        intro a b heq
        have hv := congrArg Fin.val heq
        dsimp only [skip] at hv
        split at hv <;> split at hv <;> exact Fin.ext (by omega)
      have hlt : ∀ i : Fin (n + 1), (g (skip i)).val < n := by
        intro i
        have hle := (g (skip i)).isLt
        have hne : (g (skip i)).val ≠ n := fun hvn =>
          hskip_ne i (hinj (skip i) x0 (Fin.ext (hvn.trans hx0.symm)))
        omega
      refine fin_succ_not_inj n (fun i => ⟨(g (skip i)).val, hlt i⟩) fun a b heq => ?_
      have hv : (g (skip a)).val = (g (skip b)).val := congrArg (Fin.val (n := n)) heq
      exact hskip_inj a b (hinj (skip a) (skip b) (Fin.ext hv))
    · have hlt : ∀ i : Fin (n + 1), (g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val < n := by
        intro i
        have hle := (g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).isLt
        have hne : (g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val ≠ n := fun hvn =>
          hno ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, hvn⟩
        omega
      refine fin_succ_not_inj n (fun i => ⟨(g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val, hlt i⟩)
        fun a b heq => ?_
      have hv : (g ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩).val =
          (g ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩).val := congrArg (Fin.val (n := n)) heq
      have hfg := hinj _ _ (Fin.ext hv)
      exact Fin.ext (congrArg (Fin.val (n := n + 2)) hfg)

/-- **Check 8b (`stripMap_infinite`):** `stripMap` is not covered by any finite `AtMostRegions n`. -/
theorem stripMap_infinite (n : Nat) : ¬ Spec.AtMostRegions n stripMap := by
  rintro ⟨f, hf⟩
  let stripPt : Nat → Spec.Point := fun i => (r2Half (2 * Int.ofNat i + 1), r2Int 0)
  have hpt : ∀ i : Nat, stripRegion (Int.ofNat i) (stripPt i) := fun i =>
    ⟨r2Int_lt_half (Int.ofNat i) (2 * Int.ofNat i + 1) (by omega),
      r2Half_lt_int (2 * Int.ofNat i + 1) (Int.ofNat i + 1) (by omega)⟩
  have hin : ∀ a : Fin (n + 1), ∃ j : Nat, j < n ∧ stripMap (f j) (stripPt a.val) :=
    fun a => hf (stripPt a.val) ⟨Int.ofNat a.val, hpt a.val, hpt a.val⟩
  let g : Fin (n + 1) → Fin n := fun a =>
    ⟨Classical.choose (hin a), (Classical.choose_spec (hin a)).1⟩
  refine fin_succ_not_inj n g fun a b heq => ?_
  have ha : stripMap (f (g a).val) (stripPt a.val) := (Classical.choose_spec (hin a)).2
  have hb : stripMap (f (g b).val) (stripPt b.val) := (Classical.choose_spec (hin b)).2
  have heqv : f (g a).val = f (g b).val := congrArg (fun x : Fin n => f x.val) heq
  rw [← heqv] at hb
  have hab : stripMap (stripPt a.val) (stripPt b.val) :=
    stripMap_simple.trans _ _ _ (stripMap_simple.symm _ _ ha) hb
  rcases hab with ⟨k, hka, hkb⟩
  have hka_eq : Int.ofNat a.val = k := stripRegion_disjoint (hpt a.val) hka
  have hkb_eq : Int.ofNat b.val = k := stripRegion_disjoint (hpt b.val) hkb
  exact Fin.ext (Int.ofNat.inj (hka_eq.trans hkb_eq.symm))

end R2Sanity

end SanityChecks
