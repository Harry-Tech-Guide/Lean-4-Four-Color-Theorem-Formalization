module

public import FourColorTheorem.RealPlane.RectConnectivity

@[expose] public section

/-!
# Finite Grid Discretization of `Spec.SimpleMap` (`FiniteDiscretize.lean`)

Reduces any finite simple planar map `(hm : Spec.SimpleMap m)` with `(hFin : Spec.AtMostRegions n m)`
to a concrete finite pixel grid `Fin W × Fin H` equipped with `k ≤ n` nonempty, 4-connected,
pairwise-disjoint pixel mattes `matte : Fin k → Fin W × Fin H → Bool` that preserve every
`Spec.Adjacent` boundary via 4-adjacent witness pixels.
-/

namespace RealPlane

open Spec

/-! ## 1. Pixel Grid Definitions and Pure Combinatorial Helpers -/

/-- 4-neighbor adjacency on the finite pixel grid `Fin W × Fin H`. -/
def PixelAdj {W H : Nat} (p q : Fin W × Fin H) : Prop :=
  (p.1.val + 1 = q.1.val ∧ p.2 = q.2) ∨
  (q.1.val + 1 = p.1.val ∧ p.2 = q.2) ∨
  (p.1 = q.1 ∧ p.2.val + 1 = q.2.val) ∨
  (p.1 = q.1 ∧ q.2.val + 1 = p.2.val)

theorem pixelAdj_symm {W H : Nat} {p q : Fin W × Fin H} (h : PixelAdj p q) : PixelAdj q p := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inr (Or.inl ⟨h1, h2.symm⟩)
  · exact Or.inl ⟨h1, h2.symm⟩
  · exact Or.inr (Or.inr (Or.inr ⟨h1.symm, h2⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨h1.symm, h2⟩))

theorem pixelAdj_ne {W H : Nat} {p q : Fin W × Fin H} (h : PixelAdj p q) : p ≠ q := by
  intro heq; subst heq
  rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega

/-- 4-connected path inside a boolean pixel predicate `S`. -/
inductive PixelPath {W H : Nat} (S : Fin W × Fin H → Bool) :
    Fin W × Fin H → Fin W × Fin H → Prop
  | refl (p : Fin W × Fin H) (hp : S p = true) : PixelPath S p p
  | step {p q r : Fin W × Fin H} (hp : S p = true) (hpq : PixelAdj p q)
      (hqr : PixelPath S q r) : PixelPath S p r

theorem pixelPath_trans {W H : Nat} {S : Fin W × Fin H → Bool} {p q r : Fin W × Fin H}
    (hpq : PixelPath S p q) (hqr : PixelPath S q r) : PixelPath S p r := by
  induction hpq with
  | refl _ _ => exact hqr
  | step hp hadj _ ih => exact PixelPath.step hp hadj (ih hqr)

theorem pixelPath_symm {W H : Nat} {S : Fin W × Fin H → Bool} {p q : Fin W × Fin H}
    (hpq : PixelPath S p q) : PixelPath S q p := by
  induction hpq with
  | refl a ha => exact PixelPath.refl a ha
  | @step a b _ ha hadj hbc ih =>
    have hb : S b = true := by
      cases hbc with
      | refl _ h => exact h
      | step h _ _ => exact h
    exact pixelPath_trans ih (PixelPath.step hb (pixelAdj_symm hadj) (PixelPath.refl a ha))

theorem pixelPath_mono {W H : Nat} {S1 S2 : Fin W × Fin H → Bool}
    (hsub : ∀ p, S1 p = true → S2 p = true) {p q : Fin W × Fin H}
    (hpq : PixelPath S1 p q) : PixelPath S2 p q := by
  induction hpq with
  | refl a ha => exact PixelPath.refl a (hsub a ha)
  | step ha hadj _ ih => exact PixelPath.step (hsub _ ha) hadj ih

/-- Canonical output of finite planar discretization. -/
structure FinitePixelMap (m : Spec.Map) where
  k        : Nat
  W        : Nat
  H        : Nat
  W_pos    : 0 < W
  H_pos    : 0 < H
  reps     : Fin k → Spec.Point
  rep_in   : ∀ r : Fin k, Spec.inMap m (reps r)
  rep_surj : ∀ z : Spec.Point, Spec.inMap m z → ∃ r : Fin k, m (reps r) z
  rep_disj : ∀ r s : Fin k, r ≠ s → ¬ m (reps r) (reps s)
  matte    : Fin k → Fin W × Fin H → Bool
  matte_nonempty : ∀ r : Fin k, ∃ p, matte r p = true
  matte_conn     : ∀ r : Fin k, ∀ p q, matte r p = true → matte r q = true →
                     PixelPath (matte r) p q
  matte_disj     : ∀ r s : Fin k, r ≠ s → ∀ p, ¬ (matte r p = true ∧ matte s p = true)
  matte_adj      : ∀ r s : Fin k, r ≠ s → Spec.Adjacent m (reps r) (reps s) →
                     ∃ p q : Fin W × Fin H, matte r p = true ∧ matte s q = true ∧ PixelAdj p q

theorem exists_min_nat {P : Nat → Prop} :
    ∀ n : Nat, P n → ∃ m : Nat, P m ∧ ∀ k : Nat, k < m → ¬ P k := by
  intro n hn
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases Classical.em (∃ k, k < n ∧ P k) with
    | inl h =>
      rcases h with ⟨k, hk, hPk⟩
      exact ih k hk hPk
    | inr hno =>
      exact ⟨n, hn, fun k hk hPk => hno ⟨k, hk, hPk⟩⟩

/-! ### Pure `List.Pairwise (· ≠ ·)` and `listFin` Helpers -/

theorem pairwise_ne_getElem {α : Type} :
    ∀ {L : List α}, L.Pairwise (· ≠ ·) → ∀ {i j : Nat} (hi : i < L.length) (hj : j < L.length),
      i ≠ j → L[i] ≠ L[j]
  | [], _, _, _, hi, _, _ => by simp at hi
  | a :: tl, hPw, 0, 0, _, _, hne => absurd rfl hne
  | a :: tl, hPw, 0, j + 1, _, hj, _ => by
    cases hPw with
    | cons h1 _ => exact h1 _ (List.getElem_mem (by simp at hj; omega))
  | a :: tl, hPw, i + 1, 0, hi, _, _ => by
    cases hPw with
    | cons h1 _ => exact fun h => h1 _ (List.getElem_mem (by simp at hi; omega)) h.symm
  | a :: tl, hPw, i + 1, j + 1, hi, hj, hne => by
    cases hPw with
    | cons _ htl =>
      exact pairwise_ne_getElem htl (by simp at hi; omega) (by simp at hj; omega) (by omega)

theorem pairwise_ne_map {α β : Type} {f : α → β} (hinj : ∀ x y, f x = f y → x = y) :
    ∀ {L : List α}, L.Pairwise (· ≠ ·) → (L.map f).Pairwise (· ≠ ·)
  | [], _ => List.Pairwise.nil
  | a :: tl, hPw => by
    cases hPw with
    | cons h1 htl =>
      refine List.Pairwise.cons ?_ (pairwise_ne_map hinj htl)
      intro y hy heq
      rcases List.mem_map.mp hy with ⟨z, hz, rfl⟩
      exact h1 z hz (hinj a z heq)

theorem pairwise_ne_filter {α : Type} (p : α → Bool) :
    ∀ {L : List α}, L.Pairwise (· ≠ ·) → (L.filter p).Pairwise (· ≠ ·)
  | [], _ => List.Pairwise.nil
  | a :: tl, hPw => by
    cases hPw with
    | cons h1 htl =>
      dsimp [List.filter]
      cases hpa : p a
      · exact pairwise_ne_filter p htl
      · refine List.Pairwise.cons ?_ (pairwise_ne_filter p htl)
        intro y hy
        exact h1 y (List.mem_filter.mp hy).1

theorem pairwise_ne_append {α : Type} :
    ∀ {L1 L2 : List α}, L1.Pairwise (· ≠ ·) → L2.Pairwise (· ≠ ·) →
      (∀ x ∈ L1, ∀ y ∈ L2, x ≠ y) → (L1 ++ L2).Pairwise (· ≠ ·)
  | [], _, _, h2, _ => h2
  | a :: tl, L2, h1, h2, hdisj => by
    cases h1 with
    | cons ha htl =>
      refine List.Pairwise.cons ?_ (pairwise_ne_append htl h2 (fun x hx => hdisj x (List.Mem.tail a hx)) )
      intro y hy
      rcases List.mem_append.mp hy with hy1 | hy2
      · exact ha y hy1
      · exact hdisj a (List.Mem.head tl) y hy2

theorem pairwise_ne_flatMap {α β : Type} {f : α → List β}
    (hf : ∀ a, (f a).Pairwise (· ≠ ·))
    (hdisj : ∀ a b, a ≠ b → ∀ x ∈ f a, ∀ y ∈ f b, x ≠ y) :
    ∀ {L : List α}, L.Pairwise (· ≠ ·) → (L.flatMap f).Pairwise (· ≠ ·)
  | [], _ => List.Pairwise.nil
  | a :: tl, hPw => by
    cases hPw with
    | cons ha htl =>
      exact pairwise_ne_append (hf a) (pairwise_ne_flatMap hf hdisj htl)
        (fun x hx y hy => by
          rcases List.mem_flatMap.mp hy with ⟨b, hb, hyb⟩
          exact hdisj a b (ha b hb) x hx y hyb)

def listFin : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 => (listFin n).map Fin.castSucc ++ [Fin.last n]

theorem mem_listFin : ∀ {n : Nat} (i : Fin n), i ∈ listFin n
  | 0, i => Fin.elim0 i
  | n + 1, i => by
    unfold listFin
    by_cases h : i.val = n
    · have hi : i = Fin.last n := Fin.ext h
      rw [hi]
      exact List.mem_append_right _ (List.Mem.head [])
    · have hlt : i.val < n := by have := i.isLt; omega
      let j : Fin n := ⟨i.val, hlt⟩
      have hj : j ∈ listFin n := mem_listFin j
      have hi : i = Fin.castSucc j := Fin.ext rfl
      rw [hi]
      exact List.mem_append_left _ (List.mem_map_of_mem hj)

theorem pairwise_listFin : ∀ (n : Nat), (listFin n).Pairwise (· ≠ ·)
  | 0 => List.Pairwise.nil
  | n + 1 => by
    unfold listFin
    refine pairwise_ne_append
      (pairwise_ne_map (α := Fin n) (β := Fin (n + 1)) (f := Fin.castSucc)
        (fun _ _ h => Fin.ext (congrArg (@Fin.val (n + 1)) h)) (pairwise_listFin n))
      (List.Pairwise.cons (fun _ h => by cases h) List.Pairwise.nil)
      (fun x hx y hy heq => by
        rcases List.mem_map.mp hx with ⟨a, _, rfl⟩
        rcases List.mem_singleton.mp hy with rfl
        have hv := congrArg Fin.val heq
        dsimp [Fin.castSucc, Fin.last] at hv
        omega)

theorem if_pos' {α : Type} {c : Prop} [Decidable c] {a b : α} (hc : c) :
    (if c then a else b) = a := by split <;> first | rfl | contradiction

theorem if_neg' {α : Type} {c : Prop} [Decidable c] {a b : α} (hnc : ¬ c) :
    (if c then a else b) = b := by split <;> first | contradiction | rfl

theorem dif_pos' {α : Type} {c : Prop} [Decidable c] {a : c → α} {b : ¬ c → α} (hc : c) :
    (if h : c then a h else b h) = a hc := by split; rfl; contradiction

theorem dif_neg' {α : Type} {c : Prop} [Decidable c] {a : c → α} {b : ¬ c → α} (hnc : ¬ c) :
    (if h : c then a h else b h) = b hnc := by split; contradiction; rfl

theorem list_head?_eq_getElem_zero {α : Type} :
    ∀ (L : List α) (hne : 0 < L.length), L.head? = some (L[0]'hne)
  | [], hne => by simp at hne
  | _ :: _, _ => rfl

theorem list_getLast?_eq_getElem_last {α : Type} :
    ∀ (L : List α) (hne : 0 < L.length), L.getLast? = some (L[L.length - 1]'(by omega))
  | [], hne => by simp at hne
  | [_], _ => rfl
  | _ :: b :: tl, _ => by
    change (b :: tl).getLast? = some ((b :: tl)[tl.length]'(by simp))
    simpa using list_getLast?_eq_getElem_last (b :: tl) (by simp)

theorem pairwise_symm_getElem {α : Type} {R : α → α → Prop} (hSymm : ∀ x y, R x y → R y x) :
    ∀ {L : List α}, L.Pairwise R → ∀ {i j : Nat} (hi : i < L.length) (hj : j < L.length),
      i ≠ j → R L[i] L[j]
  | [], _, _, _, hi, _, _ => by simp at hi
  | _ :: _, hPw, 0, 0, _, _, hne => absurd rfl hne
  | _ :: tl, hPw, 0, j + 1, _, hj, _ => by
    cases hPw with
    | cons h1 _ => exact h1 _ (List.getElem_mem (by simp at hj; omega))
  | _ :: tl, hPw, i + 1, 0, hi, _, _ => by
    cases hPw with
    | cons h1 _ => exact hSymm _ _ (h1 _ (List.getElem_mem (by simp at hi; omega)))
  | _ :: tl, hPw, i + 1, j + 1, hi, hj, hne => by
    cases hPw with
    | cons _ htl =>
      exact pairwise_symm_getElem hSymm htl (by simp at hi; omega) (by simp at hj; omega) (by omega)

/-! ## 2. Deduplication of `AtMostRegions` into Distinct Representatives -/

section
open Classical

noncomputable def distinctRepsAux (m : Spec.Map) (f : Nat → Spec.Point) : Nat → List Spec.Point
  | 0 => []
  | i + 1 =>
    if Spec.inMap m (f i) ∧ ∀ p ∈ distinctRepsAux m f i, ¬ m p (f i) then
      distinctRepsAux m f i ++ [f i]
    else
      distinctRepsAux m f i

theorem distinctRepsAux_inMap (m : Spec.Map) (f : Nat → Spec.Point) :
    ∀ n : Nat, ∀ p ∈ distinctRepsAux m f n, Spec.inMap m p
  | 0, _, h => by cases h
  | i + 1, p, hp => by
    dsimp only [distinctRepsAux] at hp
    by_cases hcond : Spec.inMap m (f i) ∧ ∀ p ∈ distinctRepsAux m f i, ¬ m p (f i)
    · rw [if_pos' hcond] at hp
      rcases List.mem_append.mp hp with hp1 | hp2
      · exact distinctRepsAux_inMap m f i p hp1
      · rcases List.mem_singleton.mp hp2 with rfl
        exact hcond.1
    · rw [if_neg' hcond] at hp
      exact distinctRepsAux_inMap m f i p hp

theorem pairwise_rel_append {α : Type} {R : α → α → Prop} :
    ∀ {L1 L2 : List α}, L1.Pairwise R → L2.Pairwise R →
      (∀ x ∈ L1, ∀ y ∈ L2, R x y) → (L1 ++ L2).Pairwise R
  | [], _, _, h2, _ => h2
  | a :: tl, L2, h1, h2, hrel => by
    cases h1 with
    | cons ha htl =>
      refine List.Pairwise.cons ?_ (pairwise_rel_append htl h2 (fun x hx => hrel x (List.Mem.tail a hx)))
      intro y hy
      rcases List.mem_append.mp hy with hy1 | hy2
      · exact ha y hy1
      · exact hrel a (List.Mem.head tl) y hy2

theorem distinctRepsAux_pairwise (hm : Spec.PlainMap m) (f : Nat → Spec.Point) :
    ∀ n : Nat, (distinctRepsAux m f n).Pairwise (fun x y => ¬ m x y)
  | 0 => List.Pairwise.nil
  | n + 1 => by
    dsimp only [distinctRepsAux]
    by_cases hcond : Spec.inMap m (f n) ∧ ∀ p ∈ distinctRepsAux m f n, ¬ m p (f n)
    · rw [if_pos' hcond]
      refine pairwise_rel_append (distinctRepsAux_pairwise hm f n)
        (List.Pairwise.cons (fun _ h => by cases h) List.Pairwise.nil) ?_
      intro x hx y hy
      rcases List.mem_singleton.mp hy with rfl
      exact hcond.2 x hx
    · rw [if_neg' hcond]
      exact distinctRepsAux_pairwise hm f n

theorem distinctRepsAux_disj (hm : Spec.PlainMap m) (f : Nat → Spec.Point)
    (n i j : Nat) (hi : i < (distinctRepsAux m f n).length)
    (hj : j < (distinctRepsAux m f n).length) (hne : i ≠ j) :
    ¬ m ((distinctRepsAux m f n)[i]) ((distinctRepsAux m f n)[j]) :=
  pairwise_symm_getElem (fun _ _ h h' => h (hm.symm _ _ h'))
    (distinctRepsAux_pairwise hm f n) hi hj hne

theorem distinctRepsAux_covers (hm : Spec.PlainMap m) (f : Nat → Spec.Point) :
    ∀ n : Nat, ∀ j : Nat, j < n → Spec.inMap m (f j) →
      ∃ p ∈ distinctRepsAux m f n, m p (f j)
  | 0, _, hj, _ => by omega
  | n + 1, j, hj, hin => by
    dsimp only [distinctRepsAux]
    by_cases hjlt : j < n
    · rcases distinctRepsAux_covers hm f n j hjlt hin with ⟨p, hp, hmp⟩
      by_cases hcond : Spec.inMap m (f n) ∧ ∀ q ∈ distinctRepsAux m f n, ¬ m q (f n)
      · rw [if_pos' hcond]
        exact ⟨p, List.mem_append_left _ hp, hmp⟩
      · rw [if_neg' hcond]
        exact ⟨p, hp, hmp⟩
    · have hjeq : j = n := by omega
      subst hjeq
      by_cases hcond : Spec.inMap m (f j) ∧ ∀ p ∈ distinctRepsAux m f j, ¬ m p (f j)
      · rw [if_pos' hcond]
        exact ⟨f j, List.mem_append_right _ (List.Mem.head []), hin⟩
      · rw [if_neg' hcond]
        apply Classical.byContradiction
        intro hno
        apply hcond
        exact ⟨hin, fun p hp hmp => hno ⟨p, hp, hmp⟩⟩

/-- Deduplicated canonical representatives from `AtMostRegions n m`. -/
structure DedupReps (m : Spec.Map) where
  k        : Nat
  reps     : Fin k → Spec.Point
  rep_in   : ∀ r : Fin k, Spec.inMap m (reps r)
  rep_surj : ∀ z : Spec.Point, Spec.inMap m z → ∃ r : Fin k, m (reps r) z
  rep_disj : ∀ r s : Fin k, r ≠ s → ¬ m (reps r) (reps s)

noncomputable def mkDedupReps {m : Spec.Map} {n : Nat}
    (hm : Spec.SimpleMap m) (hFin : Spec.AtMostRegions n m) : DedupReps m :=
  let f := Classical.choose hFin
  have hf : ∀ z, Spec.inMap m z → ∃ i, i < n ∧ m (f i) z := Classical.choose_spec hFin
  let L := distinctRepsAux m f n
  { k := L.length
    reps := fun r => L[r.val]'r.isLt
    rep_in := fun r => distinctRepsAux_inMap m f n _ (List.getElem_mem r.isLt)
    rep_surj := fun z hz => by
      rcases hf z hz with ⟨i, hi, hmiz⟩
      have hfi_in : Spec.inMap m (f i) := hm.trans (f i) z (f i) hmiz (hm.symm (f i) z hmiz)
      rcases distinctRepsAux_covers hm.toPlainMap f n i hi hfi_in with ⟨p, hpL, hmpi⟩
      rcases List.getElem_of_mem hpL with ⟨idx, hidx, rfl⟩
      exact ⟨⟨idx, hidx⟩, hm.trans _ (f i) z hmpi hmiz⟩
    rep_disj := fun r s hrs => distinctRepsAux_disj hm.toPlainMap f n r.val s.val r.isLt s.isLt
      (fun hval => hrs (Fin.ext hval)) }

/-! ## 3. Separating `notCorner` Boundary Boxes Between Adjacent Regions -/

noncomputable def orderedPairs (k : Nat) : List (Fin k × Fin k) :=
  (listFin k).flatMap (fun r => ((listFin k).filter (fun s => decide (r.val < s.val))).map (fun s => (r, s)))

theorem mem_orderedPairs {k : Nat} (r s : Fin k) :
    (r, s) ∈ orderedPairs k ↔ r.val < s.val := by
  unfold orderedPairs
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨a, _, ha⟩
    rw [List.mem_map] at ha
    rcases ha with ⟨b, hb, heq⟩
    rw [List.mem_filter] at hb
    cases heq
    exact decide_eq_true_iff.mp hb.2
  · intro hlt
    refine ⟨r, mem_listFin r, ?_⟩
    rw [List.mem_map]
    refine ⟨s, List.mem_filter.mpr ⟨mem_listFin s, decide_eq_true_iff.mpr hlt⟩, rfl⟩

theorem pairwise_orderedPairs (k : Nat) : (orderedPairs k).Pairwise (· ≠ ·) := by
  unfold orderedPairs
  refine pairwise_ne_flatMap ?_ ?_ (pairwise_listFin k)
  · intro a
    refine pairwise_ne_map (fun s1 s2 h => congrArg Prod.snd h) (pairwise_ne_filter _ (pairwise_listFin k))
  · intro a b hab x hxa y hyb heq
    rcases List.mem_map.mp hxa with ⟨s1, _, rfl⟩
    rcases List.mem_map.mp hyb with ⟨s2, _, rfl⟩
    exact hab (congrArg Prod.fst heq)

theorem sepOpenHalves {p q : Spec.Point} (hpq : p ≠ q) :
    ∃ U V : Spec.Region, Spec.IsOpen U ∧ Spec.IsOpen V ∧ U p ∧ V q ∧ ∀ w, ¬ (U w ∧ V w) := by
  have hltOpen : ∀ c : Spec.Real, Spec.IsOpen (fun w : Spec.Point => Spec.Real.lt w.1 c) := by
    intro c w hw
    rcases real_exists_lt w.1 with ⟨x1, hx1⟩
    rcases real_exists_lt w.2 with ⟨y1, hy1⟩
    rcases real_exists_gt w.2 with ⟨y2, hy2⟩
    exact ⟨x1, c, y1, y2, ⟨hx1, hw, hy1, hy2⟩, fun z hz => hz.2.1⟩
  have hgtOpen : ∀ c : Spec.Real, Spec.IsOpen (fun w : Spec.Point => Spec.Real.lt c w.1) := by
    intro c w hw
    rcases real_exists_gt w.1 with ⟨x2, hx2⟩
    rcases real_exists_lt w.2 with ⟨y1, hy1⟩
    rcases real_exists_gt w.2 with ⟨y2, hy2⟩
    exact ⟨c, x2, y1, y2, ⟨hw, hx2, hy1, hy2⟩, fun z hz => hz.1⟩
  have hltOpenY : ∀ c : Spec.Real, Spec.IsOpen (fun w : Spec.Point => Spec.Real.lt w.2 c) := by
    intro c w hw
    rcases real_exists_lt w.1 with ⟨x1, hx1⟩
    rcases real_exists_gt w.1 with ⟨x2, hx2⟩
    rcases real_exists_lt w.2 with ⟨y1, hy1⟩
    exact ⟨x1, x2, y1, c, ⟨hx1, hx2, hy1, hw⟩, fun z hz => hz.2.2.2⟩
  have hgtOpenY : ∀ c : Spec.Real, Spec.IsOpen (fun w : Spec.Point => Spec.Real.lt c w.2) := by
    intro c w hw
    rcases real_exists_lt w.1 with ⟨x1, hx1⟩
    rcases real_exists_gt w.1 with ⟨x2, hx2⟩
    rcases real_exists_gt w.2 with ⟨y2, hy2⟩
    exact ⟨x1, x2, c, y2, ⟨hx1, hx2, hw, hy2⟩, fun z hz => hz.2.2.1⟩
  by_cases hx : p.1 = q.1
  · have hy : p.2 ≠ q.2 := fun hy => hpq (Prod.ext hx hy)
    rcases real_lt_trichotomy p.2 q.2 with hpq2 | heq2 | hqp2
    · rcases exists_rat_between hpq2 with ⟨c, hc1, hc2⟩
      exact ⟨_, _, hltOpenY (Real.ofRat c), hgtOpenY (Real.ofRat c), hc1, hc2,
        fun _ ⟨h1, h2⟩ => real_lt_asymm h1 h2⟩
    · exact absurd heq2 hy
    · rcases exists_rat_between hqp2 with ⟨c, hc1, hc2⟩
      exact ⟨_, _, hgtOpenY (Real.ofRat c), hltOpenY (Real.ofRat c), hc2, hc1,
        fun _ ⟨h1, h2⟩ => real_lt_asymm h1 h2⟩
  · rcases real_lt_trichotomy p.1 q.1 with hpq1 | heq1 | hqp1
    · rcases exists_rat_between hpq1 with ⟨c, hc1, hc2⟩
      exact ⟨_, _, hltOpen (Real.ofRat c), hgtOpen (Real.ofRat c), hc1, hc2,
        fun _ ⟨h1, h2⟩ => real_lt_asymm h1 h2⟩
    · exact absurd heq1 hx
    · rcases exists_rat_between hqp1 with ⟨c, hc1, hc2⟩
      exact ⟨_, _, hgtOpen (Real.ofRat c), hltOpen (Real.ofRat c), hc2, hc1,
        fun _ ⟨h1, h2⟩ => real_lt_asymm h1 h2⟩

theorem region_whole_isOpen : Spec.IsOpen (fun _ : Spec.Point => True) := fun z _ => by
  rcases real_exists_lt z.1 with ⟨x1, hx1⟩
  rcases real_exists_gt z.1 with ⟨x2, hx2⟩
  rcases real_exists_lt z.2 with ⟨y1, hy1⟩
  rcases real_exists_gt z.2 with ⟨y2, hy2⟩
  exact ⟨x1, x2, y1, y2, ⟨hx1, hx2, hy1, hy2⟩, fun _ _ => trivial⟩

theorem adjPt_not_cl_other {m : Spec.Map} (hm : Spec.PlainMap m) (D : DedupReps m)
    {r s t : Fin D.k} (hrs : r ≠ s) (htr : t ≠ r) (hts : t ≠ s)
    {b : Spec.Point} (hb_nc : Spec.notCorner m b)
    (hclr : Spec.Closure (m (D.reps r)) b)
    (hcls : Spec.Closure (m (D.reps s)) b) :
    ¬ Spec.Closure (m (D.reps t)) b := by
  intro hclt
  rcases hb_nc with ⟨g, hg⟩
  rcases hg (D.reps r) ⟨D.rep_in r, hclr⟩ with ⟨ir, hir, hmr⟩
  rcases hg (D.reps s) ⟨D.rep_in s, hcls⟩ with ⟨is_, his, hms⟩
  rcases hg (D.reps t) ⟨D.rep_in t, hclt⟩ with ⟨it, hit, hmt⟩
  have hpair : ir = is_ ∨ ir = it ∨ is_ = it := by omega
  rcases hpair with h1 | h2 | h3
  · rw [h1] at hmr
    exact D.rep_disj r s hrs (hm.trans _ _ _ (hm.symm _ _ hmr.1) hms.1)
  · rw [h2] at hmr
    exact D.rep_disj t r htr (hm.trans _ _ _ (hm.symm _ _ hmt.1) hmr.1)
  · rw [h3] at hms
    exact D.rep_disj t s hts (hm.trans _ _ _ (hm.symm _ _ hmt.1) hms.1)

structure BoundaryBoxes (m : Spec.Map) (D : DedupReps m) where
  adjPairs : List (Fin D.k × Fin D.k)
  Q        : Fin adjPairs.length → DyadicBox
  pw_ne    : adjPairs.Pairwise (· ≠ ·)
  adj_prop : ∀ p ∈ adjPairs, p.1.val < p.2.val ∧ Spec.Adjacent m (D.reps p.1) (D.reps p.2)
  adj_mem  : ∀ r s : Fin D.k, r.val < s.val → Spec.Adjacent m (D.reps r) (D.reps s) → (r, s) ∈ adjPairs
  Q_avoid  : ∀ i : Fin adjPairs.length, ∀ w, (Q i).closedRect w →
               ∀ t : Fin D.k, t ≠ (adjPairs[i]).1 → t ≠ (adjPairs[i]).2 → ¬ m (D.reps t) w
  Q_disj   : ∀ i j : Fin adjPairs.length, i ≠ j → ∀ w, ¬ ((Q i).closedRect w ∧ (Q j).closedRect w)
  Q_hits   : ∀ i : Fin adjPairs.length,
               (∃ q1 : Spec.Point, (Q i).openRect q1 ∧ m (D.reps (adjPairs[i]).1) q1) ∧
               (∃ q2 : Spec.Point, (Q i).openRect q2 ∧ m (D.reps (adjPairs[i]).2) q2)

noncomputable def buildBoundaryBoxes {m : Spec.Map} (hm : Spec.SimpleMap m) (D : DedupReps m) :
    BoundaryBoxes m D :=
  let adjPairs := (orderedPairs D.k).filter (fun p => decide (Spec.Adjacent m (D.reps p.1) (D.reps p.2)))
  have hpw : adjPairs.Pairwise (· ≠ ·) := pairwise_ne_filter _ (pairwise_orderedPairs D.k)
  have hmem_iff : ∀ r s : Fin D.k, (r, s) ∈ adjPairs ↔ r.val < s.val ∧ Spec.Adjacent m (D.reps r) (D.reps s) := by
    intro r s
    simp [adjPairs, List.mem_filter, mem_orderedPairs]
  let bPt : Fin adjPairs.length → Spec.Point := fun i =>
    Classical.choose ((hmem_iff (adjPairs[i]).1 (adjPairs[i]).2).mp (List.getElem_mem i.isLt)).2
  have hbPt_spec : ∀ i : Fin adjPairs.length,
      Spec.notCorner m (bPt i) ∧
      Spec.Closure (m (D.reps (adjPairs[i]).1)) (bPt i) ∧
      Spec.Closure (m (D.reps (adjPairs[i]).2)) (bPt i) := fun i =>
    Classical.choose_spec ((hmem_iff (adjPairs[i]).1 (adjPairs[i]).2).mp (List.getElem_mem i.isLt)).2
  have hbPt_not_other : ∀ (i : Fin adjPairs.length) (t : Fin D.k),
      t ≠ (adjPairs[i]).1 → t ≠ (adjPairs[i]).2 → ¬ Spec.Closure (m (D.reps t)) (bPt i) := by
    intro i t h1 h2
    have hlt := ((hmem_iff (adjPairs[i]).1 (adjPairs[i]).2).mp (List.getElem_mem i.isLt)).1
    have hrs : (adjPairs[i]).1 ≠ (adjPairs[i]).2 := fun heq => by rw [heq] at hlt; exact Nat.lt_irrefl _ hlt
    exact adjPt_not_cl_other hm.toPlainMap D hrs h1 h2 (hbPt_spec i).1 (hbPt_spec i).2.1 (hbPt_spec i).2.2
  have hbPt_inj : ∀ {i j : Fin adjPairs.length}, i ≠ j → bPt i ≠ bPt j := by
    intro i j hij heq
    have hpij : adjPairs[i] ≠ adjPairs[j] :=
      pairwise_ne_getElem hpw i.isLt j.isLt (fun hval => hij (Fin.ext hval))
    have hlt_i := ((hmem_iff (adjPairs[i]).1 (adjPairs[i]).2).mp (List.getElem_mem i.isLt)).1
    have hlt_j := ((hmem_iff (adjPairs[j]).1 (adjPairs[j]).2).mp (List.getElem_mem j.isLt)).1
    by_cases h1 : (adjPairs[j]).1 ≠ (adjPairs[i]).1 ∧ (adjPairs[j]).1 ≠ (adjPairs[i]).2
    · exact hbPt_not_other i _ h1.1 h1.2 (heq ▸ (hbPt_spec j).2.1)
    · by_cases h2 : (adjPairs[j]).2 ≠ (adjPairs[i]).1 ∧ (adjPairs[j]).2 ≠ (adjPairs[i]).2
      · exact hbPt_not_other i _ h2.1 h2.2 (heq ▸ (hbPt_spec j).2.2)
      · exfalso; apply hpij; apply Prod.ext <;> omega
  let avoidBox : ∀ (i : Fin adjPairs.length) (t : Fin D.k),
      t ≠ (adjPairs[i]).1 → t ≠ (adjPairs[i]).2 → DyadicBox := fun i t h1 h2 =>
    Classical.choose (not_closure_iff_exists_dyadicBox.mp (hbPt_not_other i t h1 h2))
  have havoid_spec : ∀ i t h1 h2,
      (avoidBox i t h1 h2).openRect (bPt i) ∧ ∀ w, (avoidBox i t h1 h2).closedRect w → ¬ m (D.reps t) w :=
    fun i t h1 h2 => Classical.choose_spec (not_closure_iff_exists_dyadicBox.mp (hbPt_not_other i t h1 h2))
  let sepPair : ∀ (i j : Fin adjPairs.length), i.val < j.val →
      { uv : Spec.Region × Spec.Region //
        Spec.IsOpen uv.1 ∧ Spec.IsOpen uv.2 ∧ uv.1 (bPt i) ∧ uv.2 (bPt j) ∧ ∀ w, ¬ (uv.1 w ∧ uv.2 w) } :=
    fun i j hij =>
      have hne : i ≠ j := fun h => by rw [h] at hij; exact Nat.lt_irrefl _ hij
      have hEx : ∃ uv : Spec.Region × Spec.Region,
          Spec.IsOpen uv.1 ∧ Spec.IsOpen uv.2 ∧ uv.1 (bPt i) ∧ uv.2 (bPt j) ∧ ∀ w, ¬ (uv.1 w ∧ uv.2 w) := by
        rcases sepOpenHalves (hbPt_inj hne) with ⟨U, V, hU, hV, hUi, hVj, hdisj⟩
        exact ⟨(U, V), hU, hV, hUi, hVj, hdisj⟩
      ⟨Classical.choose hEx, Classical.choose_spec hEx⟩
  let openList : Fin adjPairs.length → List Spec.Region := fun i =>
    ((listFin D.k).map fun t =>
      if h : t ≠ (adjPairs[i]).1 ∧ t ≠ (adjPairs[i]).2 then (avoidBox i t h.1 h.2).openRect
      else fun _ => True) ++
    ((listFin adjPairs.length).map fun j =>
      if hij : i.val < j.val then (sepPair i j hij).val.1
      else if hji : j.val < i.val then (sepPair j i hji).val.2
      else fun _ => True)
  have hopenList_valid : ∀ (i : Fin adjPairs.length) (r : Spec.Region), r ∈ openList i → Spec.IsOpen r ∧ r (bPt i) := by
    intro i r hr
    rcases List.mem_append.mp hr with hr1 | hr2
    · rcases List.mem_map.mp hr1 with ⟨t, _, rfl⟩
      by_cases h : t ≠ (adjPairs[i]).1 ∧ t ≠ (adjPairs[i]).2
      · rw [dif_pos' h]
        exact ⟨(avoidBox i t h.1 h.2).openRect_isOpen, (havoid_spec i t h.1 h.2).1⟩
      · rw [dif_neg' h]
        exact ⟨region_whole_isOpen, trivial⟩
    · rcases List.mem_map.mp hr2 with ⟨j, _, rfl⟩
      by_cases hij : i.val < j.val
      · rw [dif_pos' hij]
        exact ⟨(sepPair i j hij).property.1, (sepPair i j hij).property.2.2.1⟩
      · by_cases hji : j.val < i.val
        · rw [dif_neg' hij, dif_pos' hji]
          exact ⟨(sepPair j i hji).property.2.1, (sepPair j i hji).property.2.2.2.1⟩
        · rw [dif_neg' hij, dif_neg' hji]
          exact ⟨region_whole_isOpen, trivial⟩
  let qBoxSpec : ∀ i : Fin adjPairs.length,
      { B : DyadicBox // B.openRect (bPt i) ∧ ∀ r ∈ openList i, ∀ w, B.closedRect w → r w } := fun i =>
    have hEx : ∃ B : DyadicBox, B.openRect (bPt i) ∧ ∀ r ∈ openList i, ∀ w, B.closedRect w → r w := by
      rcases isOpen_list_inter (openList i) (hopenList_valid i) with ⟨x1, x2, y1, y2, hb, hsub⟩
      rcases exists_dyadicBox_strictly_inside_openRect hb with ⟨B, hBb, hBsub⟩
      exact ⟨B, hBb, fun r hr w hw => hsub r hr w (hBsub w hw)⟩
    ⟨Classical.choose hEx, Classical.choose_spec hEx⟩
  let Q : Fin adjPairs.length → DyadicBox := fun i => (qBoxSpec i).val
  have hQ_open : ∀ i, (Q i).openRect (bPt i) := fun i => (qBoxSpec i).property.1
  have hQ_sub : ∀ i r, r ∈ openList i → ∀ w, (Q i).closedRect w → r w := fun i => (qBoxSpec i).property.2
  { adjPairs := adjPairs
    Q := Q
    pw_ne := hpw
    adj_prop := fun p hp => (hmem_iff p.1 p.2).mp hp
    adj_mem := fun r s hlt hadj => (hmem_iff r s).mpr ⟨hlt, hadj⟩
    Q_avoid := fun i w hw t h1 h2 => by
      let rt := if h : t ≠ (adjPairs[i]).1 ∧ t ≠ (adjPairs[i]).2 then (avoidBox i t h.1 h.2).openRect else fun _ => True
      have hmem : rt ∈ openList i := List.mem_append_left _ (List.mem_map_of_mem (mem_listFin t))
      have hrw : rt w := hQ_sub i rt hmem w hw
      have hpair : t ≠ (adjPairs[i]).1 ∧ t ≠ (adjPairs[i]).2 := ⟨h1, h2⟩
      dsimp only [rt] at hrw
      rw [dif_pos' hpair] at hrw
      exact (havoid_spec i t h1 h2).2 w ((avoidBox i t h1 h2).openRect_subset_closedRect hrw)
    Q_disj := fun i j hij w ⟨hwi, hwj⟩ => by
      rcases Nat.lt_trichotomy i.val j.val with hlt | heq | hgt
      · let r1 := if h : i.val < j.val then (sepPair i j h).val.1
                  else if h' : j.val < i.val then (sepPair j i h').val.2 else fun _ => True
        let r2 := if h : j.val < i.val then (sepPair j i h).val.1
                  else if h' : i.val < j.val then (sepPair i j h').val.2 else fun _ => True
        have hm1 : r1 ∈ openList i := List.mem_append_right _ (List.mem_map_of_mem (mem_listFin j))
        have hm2 : r2 ∈ openList j := List.mem_append_right _ (List.mem_map_of_mem (mem_listFin i))
        have hw1 : r1 w := hQ_sub i r1 hm1 w hwi
        have hw2 : r2 w := hQ_sub j r2 hm2 w hwj
        have hnot_ji : ¬ (j.val < i.val) := by omega
        simp only [r1, hlt] at hw1
        simp only [r2, hnot_ji, hlt] at hw2
        exact (sepPair i j hlt).property.2.2.2.2 w ⟨hw1, hw2⟩
      · exact hij (Fin.ext heq)
      · let r1 := if h : i.val < j.val then (sepPair i j h).val.1
                  else if h' : j.val < i.val then (sepPair j i h').val.2 else fun _ => True
        let r2 := if h : j.val < i.val then (sepPair j i h).val.1
                  else if h' : i.val < j.val then (sepPair i j h').val.2 else fun _ => True
        have hm1 : r1 ∈ openList i := List.mem_append_right _ (List.mem_map_of_mem (mem_listFin j))
        have hm2 : r2 ∈ openList j := List.mem_append_right _ (List.mem_map_of_mem (mem_listFin i))
        have hw1 : r1 w := hQ_sub i r1 hm1 w hwi
        have hw2 : r2 w := hQ_sub j r2 hm2 w hwj
        have hnot_ij : ¬ (i.val < j.val) := by omega
        simp only [r1, hnot_ij, hgt] at hw1
        simp only [r2, hgt] at hw2
        exact (sepPair j i hgt).property.2.2.2.2 w ⟨hw2, hw1⟩
    Q_hits := fun i =>
      ⟨(hbPt_spec i).2.1 (Q i).openRect (Q i).openRect_isOpen (hQ_open i),
       (hbPt_spec i).2.2 (Q i).openRect (Q i).openRect_isOpen (hQ_open i)⟩ }

end

/-! ## 4. Uniform Pixel Grid, Box Geometry, and Box-Chain Pixel Paths -/

def minInt (a b : Int) : Int := if a ≤ b then a else b
def maxInt (a b : Int) : Int := if a ≤ b then b else a

theorem minInt_le_left (a b : Int) : minInt a b ≤ a := by unfold minInt; split <;> omega
theorem minInt_le_right (a b : Int) : minInt a b ≤ b := by unfold minInt; split <;> omega
theorem le_maxInt_left (a b : Int) : a ≤ maxInt a b := by unfold maxInt; split <;> omega
theorem le_maxInt_right (a b : Int) : b ≤ maxInt a b := by unfold maxInt; split <;> omega

def maxScale : List DyadicBox → Nat
  | [] => 0
  | B :: Bs => Nat.max B.s (maxScale Bs)

theorem maxScale_ge {B : DyadicBox} : ∀ {L : List DyadicBox}, B ∈ L → B.s ≤ maxScale L
  | [], h => by cases h
  | _ :: Bs, h => by
    cases h with
    | head _ => exact Nat.le_max_left _ _
    | tail _ h' => exact Nat.le_trans (maxScale_ge h') (Nat.le_max_right _ _)

def scaledX1 (N : Nat) (B : DyadicBox) : Int := B.x1 * ((2 ^ (N - B.s) : Nat) : Int)
def scaledX2 (N : Nat) (B : DyadicBox) : Int := B.x2 * ((2 ^ (N - B.s) : Nat) : Int)
def scaledY1 (N : Nat) (B : DyadicBox) : Int := B.y1 * ((2 ^ (N - B.s) : Nat) : Int)
def scaledY2 (N : Nat) (B : DyadicBox) : Int := B.y2 * ((2 ^ (N - B.s) : Nat) : Int)

theorem scaledX_lt (N : Nat) (B : DyadicBox) : scaledX1 N B < scaledX2 N B :=
  Int.mul_lt_mul_of_pos_right B.hx (Int.natCast_pos.mpr (Nat.pow_pos (by decide)))

theorem scaledY_lt (N : Nat) (B : DyadicBox) : scaledY1 N B < scaledY2 N B :=
  Int.mul_lt_mul_of_pos_right B.hy (Int.natCast_pos.mpr (Nat.pow_pos (by decide)))

def minScaledX1 (N : Nat) : List DyadicBox → Int
  | [] => 0
  | [B] => scaledX1 N B
  | B :: Bs => minInt (scaledX1 N B) (minScaledX1 N Bs)

def maxScaledX2 (N : Nat) : List DyadicBox → Int
  | [] => 1
  | [B] => scaledX2 N B
  | B :: Bs => maxInt (scaledX2 N B) (maxScaledX2 N Bs)

def minScaledY1 (N : Nat) : List DyadicBox → Int
  | [] => 0
  | [B] => scaledY1 N B
  | B :: Bs => minInt (scaledY1 N B) (minScaledY1 N Bs)

def maxScaledY2 (N : Nat) : List DyadicBox → Int
  | [] => 1
  | [B] => scaledY2 N B
  | B :: Bs => maxInt (scaledY2 N B) (maxScaledY2 N Bs)

theorem minScaledX1_le {N : Nat} {B : DyadicBox} :
    ∀ {L : List DyadicBox}, B ∈ L → minScaledX1 N L ≤ scaledX1 N B
  | [], h => by cases h
  | [_], h => by rcases List.mem_singleton.mp h with rfl; exact Int.le_refl _
  | _ :: _ :: _, h => by
    cases h with
    | head _ => exact minInt_le_left _ _
    | tail _ h' => exact Int.le_trans (minInt_le_right _ _) (minScaledX1_le h')

theorem le_maxScaledX2 {N : Nat} {B : DyadicBox} :
    ∀ {L : List DyadicBox}, B ∈ L → scaledX2 N B ≤ maxScaledX2 N L
  | [], h => by cases h
  | [_], h => by rcases List.mem_singleton.mp h with rfl; exact Int.le_refl _
  | _ :: _ :: _, h => by
    cases h with
    | head _ => exact le_maxInt_left _ _
    | tail _ h' => exact Int.le_trans (le_maxScaledX2 h') (le_maxInt_right _ _)

theorem minScaledY1_le {N : Nat} {B : DyadicBox} :
    ∀ {L : List DyadicBox}, B ∈ L → minScaledY1 N L ≤ scaledY1 N B
  | [], h => by cases h
  | [_], h => by rcases List.mem_singleton.mp h with rfl; exact Int.le_refl _
  | _ :: _ :: _, h => by
    cases h with
    | head _ => exact minInt_le_left _ _
    | tail _ h' => exact Int.le_trans (minInt_le_right _ _) (minScaledY1_le h')

theorem le_maxScaledY2 {N : Nat} {B : DyadicBox} :
    ∀ {L : List DyadicBox}, B ∈ L → scaledY2 N B ≤ maxScaledY2 N L
  | [], h => by cases h
  | [_], h => by rcases List.mem_singleton.mp h with rfl; exact Int.le_refl _
  | _ :: _ :: _, h => by
    cases h with
    | head _ => exact le_maxInt_left _ _
    | tail _ h' => exact Int.le_trans (le_maxScaledY2 h') (le_maxInt_right _ _)

/-- Grid-level boolean mask of all pixels inside refined box `B` at scale `N`. -/
def boxPixelMask (N : Nat) (Xmin Ymin : Int) (W H : Nat) (B : DyadicBox) :
    Fin W × Fin H → Bool :=
  fun p =>
    decide (scaledX1 N B ≤ Xmin + (p.1.val : Int) ∧
            Xmin + (p.1.val : Int) < scaledX2 N B ∧
            scaledY1 N B ≤ Ymin + (p.2.val : Int) ∧
            Ymin + (p.2.val : Int) < scaledY2 N B)

theorem boxPixelMask_mem_iff {N : Nat} {Xmin Ymin : Int} {W H : Nat} {B : DyadicBox}
    {p : Fin W × Fin H} :
    boxPixelMask N Xmin Ymin W H B p = true ↔
      scaledX1 N B ≤ Xmin + (p.1.val : Int) ∧
      Xmin + (p.1.val : Int) < scaledX2 N B ∧
      scaledY1 N B ≤ Ymin + (p.2.val : Int) ∧
      Ymin + (p.2.val : Int) < scaledY2 N B :=
  decide_eq_true_iff

theorem pixelPath_in_box {N : Nat} {Xmin Ymin : Int} {W H : Nat} {B : DyadicBox}
    (_hX : scaledX2 N B - Xmin ≤ (W : Int)) (_hY : scaledY2 N B - Ymin ≤ (H : Int))
    {p q : Fin W × Fin H}
    (hp : boxPixelMask N Xmin Ymin W H B p = true)
    (hq : boxPixelMask N Xmin Ymin W H B q = true) :
    PixelPath (boxPixelMask N Xmin Ymin W H B) p q := by
  let dist := Int.natAbs ((q.1.val : Int) - (p.1.val : Int)) +
              Int.natAbs ((q.2.val : Int) - (p.2.val : Int))
  have hrec : ∀ d : Nat, ∀ a b : Fin W × Fin H,
      Int.natAbs ((b.1.val : Int) - (a.1.val : Int)) +
      Int.natAbs ((b.2.val : Int) - (a.2.val : Int)) = d →
      boxPixelMask N Xmin Ymin W H B a = true →
      boxPixelMask N Xmin Ymin W H B b = true →
      PixelPath (boxPixelMask N Xmin Ymin W H B) a b := by
    intro d
    induction d with
    | zero =>
      intro a b hd ha hb
      have hx : a.1 = b.1 := Fin.ext (by omega)
      have hy : a.2 = b.2 := Fin.ext (by omega)
      cases a; cases b; dsimp at hx hy; subst hx hy
      exact PixelPath.refl _ ha
    | succ k ih =>
      intro a b hd ha hb
      have ha' := boxPixelMask_mem_iff.mp ha
      have hb' := boxPixelMask_mem_iff.mp hb
      have hb1 := b.1.isLt
      have hb2 := b.2.isLt
      by_cases hx1 : a.1.val < b.1.val
      · have hltW : a.1.val + 1 < W := by omega
        let a' : Fin W × Fin H := (⟨a.1.val + 1, hltW⟩, a.2)
        have ha'mem : boxPixelMask N Xmin Ymin W H B a' = true :=
          boxPixelMask_mem_iff.mpr ⟨by dsimp [a']; omega, by dsimp [a']; omega, ha'.2.2.1, ha'.2.2.2⟩
        have hadj : PixelAdj a a' := Or.inl ⟨rfl, rfl⟩
        have hd' : Int.natAbs ((b.1.val : Int) - (a'.1.val : Int)) +
                   Int.natAbs ((b.2.val : Int) - (a'.2.val : Int)) = k := by
          dsimp [a']; omega
        exact PixelPath.step ha hadj (ih a' b hd' ha'mem hb)
      · by_cases hx2 : b.1.val < a.1.val
        · have hltW : a.1.val - 1 < W := by have := a.1.isLt; omega
          let a' : Fin W × Fin H := (⟨a.1.val - 1, hltW⟩, a.2)
          have ha'mem : boxPixelMask N Xmin Ymin W H B a' = true :=
            boxPixelMask_mem_iff.mpr ⟨by dsimp [a']; omega, by dsimp [a']; omega, ha'.2.2.1, ha'.2.2.2⟩
          have hadj : PixelAdj a a' := Or.inr (Or.inl ⟨by dsimp [a']; omega, rfl⟩)
          have hd' : Int.natAbs ((b.1.val : Int) - (a'.1.val : Int)) +
                     Int.natAbs ((b.2.val : Int) - (a'.2.val : Int)) = k := by
            dsimp [a']; omega
          exact PixelPath.step ha hadj (ih a' b hd' ha'mem hb)
        · by_cases hy1 : a.2.val < b.2.val
          · have hltH : a.2.val + 1 < H := by omega
            let a' : Fin W × Fin H := (a.1, ⟨a.2.val + 1, hltH⟩)
            have ha'mem : boxPixelMask N Xmin Ymin W H B a' = true :=
              boxPixelMask_mem_iff.mpr ⟨ha'.1, ha'.2.1, by dsimp [a']; omega, by dsimp [a']; omega⟩
            have hadj : PixelAdj a a' := Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
            have hd' : Int.natAbs ((b.1.val : Int) - (a'.1.val : Int)) +
                       Int.natAbs ((b.2.val : Int) - (a'.2.val : Int)) = k := by
              dsimp [a']; omega
            exact PixelPath.step ha hadj (ih a' b hd' ha'mem hb)
          · have hy2 : b.2.val < a.2.val := by omega
            have hltH : a.2.val - 1 < H := by have := a.2.isLt; omega
            let a' : Fin W × Fin H := (a.1, ⟨a.2.val - 1, hltH⟩)
            have ha'mem : boxPixelMask N Xmin Ymin W H B a' = true :=
              boxPixelMask_mem_iff.mpr ⟨ha'.1, ha'.2.1, by dsimp [a']; omega, by dsimp [a']; omega⟩
            have hadj : PixelAdj a a' := Or.inr (Or.inr (Or.inr ⟨rfl, by dsimp [a']; omega⟩))
            have hd' : Int.natAbs ((b.1.val : Int) - (a'.1.val : Int)) +
                       Int.natAbs ((b.2.val : Int) - (a'.2.val : Int)) = k := by
              dsimp [a']; omega
            exact PixelPath.step ha hadj (ih a' b hd' ha'mem hb)
  exact hrec dist p q rfl hp hq

theorem box_has_pixel {N : Nat} {Xmin Ymin : Int} {W H : Nat} {B : DyadicBox}
    (hXmin : Xmin ≤ scaledX1 N B) (hXmax : scaledX2 N B - Xmin ≤ (W : Int))
    (hYmin : Ymin ≤ scaledY1 N B) (hYmax : scaledY2 N B - Ymin ≤ (H : Int)) :
    ∃ p : Fin W × Fin H, boxPixelMask N Xmin Ymin W H B p = true := by
  have hxlt := scaledX_lt N B
  have hylt := scaledY_lt N B
  let px : Nat := Int.toNat (scaledX1 N B - Xmin)
  let py : Nat := Int.toNat (scaledY1 N B - Ymin)
  have hpxW : px < W := by dsimp [px]; omega
  have hpyH : py < H := by dsimp [py]; omega
  refine ⟨(⟨px, hpxW⟩, ⟨py, hpyH⟩), boxPixelMask_mem_iff.mpr ?_⟩
  refine ⟨by dsimp [px]; omega, by dsimp [px]; omega, by dsimp [py]; omega, by dsimp [py]; omega⟩

theorem overlapping_open_boxes_share_pixel {N : Nat} {Xmin Ymin : Int} {W H : Nat}
    {B1 B2 : DyadicBox} (hN1 : B1.s ≤ N) (hN2 : B2.s ≤ N)
    (hXmin : Xmin ≤ scaledX1 N B1) (hXmax : scaledX2 N B1 - Xmin ≤ (W : Int))
    (hYmin : Ymin ≤ scaledY1 N B1) (hYmax : scaledY2 N B1 - Ymin ≤ (H : Int))
    (hOver : ∃ w : Spec.Point, B1.openRect w ∧ B2.openRect w) :
    ∃ p : Fin W × Fin H,
      boxPixelMask N Xmin Ymin W H B1 p = true ∧
      boxPixelMask N Xmin Ymin W H B2 p = true := by
  rw [← B1.refine_openRect N hN1, ← B2.refine_openRect N hN2, dyadicBox_open_overlap_iff] at hOver
  rcases hOver with ⟨hx12, hx21, hy12, hy21⟩
  have hix12 : scaledX1 N B1 < scaledX2 N B2 := by
    have := hx12; unfold DyadicBox.rx1 DyadicBox.rx2 DyadicBox.refine at this; dsimp at this
    rw [ofRat_lt_iff, dyadic_lt_iff_same] at this; exact this
  have hix21 : scaledX1 N B2 < scaledX2 N B1 := by
    have := hx21; unfold DyadicBox.rx1 DyadicBox.rx2 DyadicBox.refine at this; dsimp at this
    rw [ofRat_lt_iff, dyadic_lt_iff_same] at this; exact this
  have hiy12 : scaledY1 N B1 < scaledY2 N B2 := by
    have := hy12; unfold DyadicBox.ry1 DyadicBox.ry2 DyadicBox.refine at this; dsimp at this
    rw [ofRat_lt_iff, dyadic_lt_iff_same] at this; exact this
  have hiy21 : scaledY1 N B2 < scaledY2 N B1 := by
    have := hy21; unfold DyadicBox.ry1 DyadicBox.ry2 DyadicBox.refine at this; dsimp at this
    rw [ofRat_lt_iff, dyadic_lt_iff_same] at this; exact this
  let cx := maxInt (scaledX1 N B1) (scaledX1 N B2)
  let cy := maxInt (scaledY1 N B1) (scaledY1 N B2)
  have hcx1 : scaledX1 N B1 ≤ cx := le_maxInt_left _ _
  have hcx2 : scaledX1 N B2 ≤ cx := le_maxInt_right _ _
  have hcxlt1 : cx < scaledX2 N B1 := by
    have := scaledX_lt N B1; unfold cx maxInt; split <;> omega
  have hcxlt2 : cx < scaledX2 N B2 := by
    have := scaledX_lt N B2; unfold cx maxInt; split <;> omega
  have hcy1 : scaledY1 N B1 ≤ cy := le_maxInt_left _ _
  have hcy2 : scaledY1 N B2 ≤ cy := le_maxInt_right _ _
  have hcylt1 : cy < scaledY2 N B1 := by
    have := scaledY_lt N B1; unfold cy maxInt; split <;> omega
  have hcylt2 : cy < scaledY2 N B2 := by
    have := scaledY_lt N B2; unfold cy maxInt; split <;> omega
  let px : Nat := Int.toNat (cx - Xmin)
  let py : Nat := Int.toNat (cy - Ymin)
  have hpxW : px < W := by dsimp [px]; omega
  have hpyH : py < H := by dsimp [py]; omega
  refine ⟨(⟨px, hpxW⟩, ⟨py, hpyH⟩),
    boxPixelMask_mem_iff.mpr ⟨by dsimp [px]; omega, by dsimp [px]; omega, by dsimp [py]; omega, by dsimp [py]; omega⟩,
    boxPixelMask_mem_iff.mpr ⟨by dsimp [px]; omega, by dsimp [px]; omega, by dsimp [py]; omega, by dsimp [py]; omega⟩⟩

theorem disjoint_closed_boxes_pixels_separated {N : Nat} {Xmin Ymin : Int} {W H : Nat}
    {B1 B2 : DyadicBox} (hN1 : B1.s ≤ N) (hN2 : B2.s ≤ N)
    (hDisj : ∀ w : Spec.Point, ¬ (B1.closedRect w ∧ B2.closedRect w))
    {p q : Fin W × Fin H}
    (hp : boxPixelMask N Xmin Ymin W H B1 p = true)
    (hq : boxPixelMask N Xmin Ymin W H B2 q = true) :
    p ≠ q ∧ ¬ PixelAdj p q := by
  have hp' := boxPixelMask_mem_iff.mp hp
  have hq' := boxPixelMask_mem_iff.mp hq
  have hsep := (dyadicBox_closed_disjoint_iff (B1.refine N hN1) (B2.refine N hN2)).mp (by
    rw [B1.refine_closedRect N hN1, B2.refine_closedRect N hN2]; exact hDisj)
  have hcases : scaledX2 N B1 < scaledX1 N B2 ∨ scaledX2 N B2 < scaledX1 N B1 ∨
                scaledY2 N B1 < scaledY1 N B2 ∨ scaledY2 N B2 < scaledY1 N B1 := by
    rcases hsep with h | h | h | h
    · left; unfold DyadicBox.rx1 DyadicBox.rx2 DyadicBox.refine at h; dsimp at h
      rw [ofRat_lt_iff, dyadic_lt_iff_same] at h; exact h
    · right; left; unfold DyadicBox.rx1 DyadicBox.rx2 DyadicBox.refine at h; dsimp at h
      rw [ofRat_lt_iff, dyadic_lt_iff_same] at h; exact h
    · right; right; left; unfold DyadicBox.ry1 DyadicBox.ry2 DyadicBox.refine at h; dsimp at h
      rw [ofRat_lt_iff, dyadic_lt_iff_same] at h; exact h
    · right; right; right; unfold DyadicBox.ry1 DyadicBox.ry2 DyadicBox.refine at h; dsimp at h
      rw [ofRat_lt_iff, dyadic_lt_iff_same] at h; exact h
  have hne : p ≠ q := by
    intro heq; subst heq
    rcases hcases with h | h | h | h <;> omega
  refine ⟨hne, fun hadj => ?_⟩
  rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hy : p.2.val = q.2.val := congrArg Fin.val h2
    rcases hcases with h | h | h | h <;> omega
  · have hy : p.2.val = q.2.val := congrArg Fin.val h2
    rcases hcases with h | h | h | h <;> omega
  · have hx : p.1.val = q.1.val := congrArg Fin.val h1
    rcases hcases with h | h | h | h <;> omega
  · have hx : p.1.val = q.1.val := congrArg Fin.val h1
    rcases hcases with h | h | h | h <;> omega

theorem box_subset_open_pixelMask {N : Nat} {Xmin Ymin : Int} {W H : Nat}
    {S Q : DyadicBox} (hNS : S.s ≤ N) (hNQ : Q.s ≤ N)
    (hSub : ∀ w, S.closedRect w → Q.openRect w) :
    ∀ p : Fin W × Fin H, boxPixelMask N Xmin Ymin W H S p = true →
      boxPixelMask N Xmin Ymin W H Q p = true := by
  intro p hp
  have hp' := boxPixelMask_mem_iff.mp hp
  have hS_rx1 : S.closedRect (S.rx1, S.ry1) :=
    ⟨real_le_refl _, real_le_of_lt S.rx1_lt_rx2, real_le_refl _, real_le_of_lt S.ry1_lt_ry2⟩
  have hS_rx2 : S.closedRect (S.rx2, S.ry2) :=
    ⟨real_le_of_lt S.rx1_lt_rx2, real_le_refl _, real_le_of_lt S.ry1_lt_ry2, real_le_refl _⟩
  have h1 := hSub _ hS_rx1
  have h2 := hSub _ hS_rx2
  unfold DyadicBox.openRect Spec.OpenRect at h1 h2
  dsimp at h1 h2
  rw [← S.refine_rx1 N hNS, ← S.refine_ry1 N hNS, ← Q.refine_rx1 N hNQ, ← Q.refine_ry1 N hNQ] at h1
  rw [← S.refine_rx2 N hNS, ← S.refine_ry2 N hNS, ← Q.refine_rx2 N hNQ, ← Q.refine_ry2 N hNQ] at h2
  have hx1 : scaledX1 N Q < scaledX1 N S := by
    have := h1.1; unfold DyadicBox.rx1 DyadicBox.refine at this; dsimp at this
    rw [ofRat_lt_iff, dyadic_lt_iff_same] at this; exact this
  have hx2 : scaledX2 N S < scaledX2 N Q := by
    have := h2.2.1; unfold DyadicBox.rx2 DyadicBox.refine at this; dsimp at this
    rw [ofRat_lt_iff, dyadic_lt_iff_same] at this; exact this
  have hy1 : scaledY1 N Q < scaledY1 N S := by
    have := h1.2.2.1; unfold DyadicBox.ry1 DyadicBox.refine at this; dsimp at this
    rw [ofRat_lt_iff, dyadic_lt_iff_same] at this; exact this
  have hy2 : scaledY2 N S < scaledY2 N Q := by
    have := h2.2.2.2; unfold DyadicBox.ry2 DyadicBox.refine at this; dsimp at this
    rw [ofRat_lt_iff, dyadic_lt_iff_same] at this; exact this
  exact boxPixelMask_mem_iff.mpr ⟨by omega, by omega, by omega, by omega⟩

theorem boxChain_pixelPath {N : Nat} {Xmin Ymin : Int} {W H : Nat}
    (P : Fin W × Fin H → Bool) (allBoxes : List DyadicBox)
    (hBounds : ∀ B ∈ allBoxes, B.s ≤ N ∧
      Xmin ≤ scaledX1 N B ∧ scaledX2 N B - Xmin ≤ (W : Int) ∧
      Ymin ≤ scaledY1 N B ∧ scaledY2 N B - Ymin ≤ (H : Int))
    {C : List DyadicBox} (hChain : DyadicBoxChain C) :
    (∀ B ∈ C, B ∈ allBoxes) →
    (∀ B ∈ C, ∀ p, boxPixelMask N Xmin Ymin W H B p = true → P p = true) →
    ∀ B0, C.head? = some B0 → ∀ p0, boxPixelMask N Xmin Ymin W H B0 p0 = true →
    ∀ B ∈ C, ∀ p, boxPixelMask N Xmin Ymin W H B p = true → PixelPath P p0 p := by
  induction hChain with
  | single B1 =>
    intro hAll hSubP B0 hHead p0 hp0 B hB p hp
    have hB0 : B0 = B1 := (Option.some.inj hHead).symm
    have hBeq : B = B1 := List.mem_singleton.mp hB
    rw [hB0] at hp0
    rw [hBeq] at hp
    have hb := hBounds B1 (hAll B1 (List.Mem.head _))
    exact pixelPath_mono (fun x hx => hSubP B1 (List.Mem.head _) x hx)
      (pixelPath_in_box hb.2.2.1 hb.2.2.2.2 hp0 hp)
  | cons B1 B2 rest hOver hRest ih =>
    intro hAll hSubP B0 hHead p0 hp0 B hB p hp
    have hB0 : B1 = B0 := Option.some.inj hHead
    subst hB0
    have hB1 := hBounds B1 (hAll B1 (List.Mem.head _))
    have hB2 := hBounds B2 (hAll B2 (List.Mem.tail _ (List.Mem.head _)))
    rcases overlapping_open_boxes_share_pixel hB1.1 hB2.1 hB1.2.1 hB1.2.2.1 hB1.2.2.2.1 hB1.2.2.2.2 hOver with
      ⟨sh, hsh1, hsh2⟩
    have hP0_to_sh : PixelPath P p0 sh :=
      pixelPath_mono (fun x hx => hSubP B1 (List.Mem.head _) x hx)
        (pixelPath_in_box hB1.2.2.1 hB1.2.2.2.2 hp0 hsh1)
    cases hB with
    | head _ =>
      exact pixelPath_mono (fun x hx => hSubP B1 (List.Mem.head _) x hx)
        (pixelPath_in_box hB1.2.2.1 hB1.2.2.2.2 hp0 hp)
    | tail _ hBrest =>
      exact pixelPath_trans hP0_to_sh
        (ih (fun X hX => hAll X (List.Mem.tail _ hX))
            (fun X hX => hSubP X (List.Mem.tail _ hX))
            B2 rfl sh hsh2 B hBrest p hp)

/-! ## 5. Shortest Bridge Paths and Final Discretization Structure -/

inductive ListAdj {α : Type} (R : α → α → Prop) : List α → Prop
  | nil : ListAdj R []
  | singleton (a : α) : ListAdj R [a]
  | cons (a b : α) (tl : List α) (h : R a b) (htl : ListAdj R (b :: tl)) : ListAdj R (a :: b :: tl)

theorem listAdj_getElem {α : Type} {R : α → α → Prop} :
    ∀ {π : List α}, ListAdj R π → ∀ i : Nat, (hi : i + 1 < π.length) →
      R (π[i]) (π[i + 1])
  | [], _, i, hi => by simp at hi
  | [_], _, i, hi => by simp at hi
  | _ :: _ :: _, .cons _ _ _ h _, 0, _ => h
  | _ :: b :: tl, .cons _ _ _ _ htl, i + 1, hi =>
    listAdj_getElem htl i (by simp at hi; simp; omega)

theorem listAdj_take {α : Type} {R : α → α → Prop} :
    ∀ {π : List α} (k : Nat), ListAdj R π → ListAdj R (π.take k)
  | [], _, _ => by simp; exact ListAdj.nil
  | _ :: _, 0, _ => ListAdj.nil
  | a :: _, 1, _ => ListAdj.singleton a
  | [a], _ + 2, _ => ListAdj.singleton a
  | a :: b :: tl, k + 2, .cons _ _ _ h htl =>
    ListAdj.cons a b (tl.take k) h (by simpa [List.take] using listAdj_take (k + 1) htl)

theorem listAdj_drop {α : Type} {R : α → α → Prop} :
    ∀ {π : List α} (k : Nat), ListAdj R π → ListAdj R (π.drop k)
  | π, 0, h => h
  | [], _ + 1, _ => ListAdj.nil
  | [_], _ + 1, _ => by simp [List.drop]; exact ListAdj.nil
  | _ :: b :: tl, k + 1, .cons _ _ _ _ htl => listAdj_drop k htl

theorem list_getLast?_cons_of_ne_nil {α : Type} (a : α) :
    ∀ {L : List α}, L ≠ [] → (a :: L).getLast? = L.getLast?
  | [], h => absurd rfl h
  | _ :: _, _ => rfl

theorem list_take_ne_nil {α : Type} :
    ∀ (L : List α) (k : Nat), L ≠ [] → 0 < k → L.take k ≠ []
  | [], _, h, _ => absurd rfl h
  | _ :: _, 0, _, hk => by omega
  | _ :: _, _ + 1, _, _ => List.cons_ne_nil _ _

theorem list_drop_head? {α : Type} :
    ∀ (L : List α) (t : Nat) (ht : t < L.length), (L.drop t).head? = some L[t]
  | [], _, ht => by simp at ht
  | _ :: _, 0, _ => rfl
  | _ :: tl, t + 1, ht => list_drop_head? tl t (by simp at ht; omega)

theorem list_drop_getLast? {α : Type} :
    ∀ (L : List α) (t : Nat), t < L.length → (L.drop t).getLast? = L.getLast?
  | [], _, ht => by simp at ht
  | [_], 0, _ => rfl
  | [_], _ + 1, ht => by simp at ht
  | _ :: _ :: _, 0, _ => rfl
  | _ :: b :: tl, t + 1, ht => by
    change ((b :: tl).drop t).getLast? = (b :: tl).getLast?
    exact list_drop_getLast? (b :: tl) t (by simp at ht; simp; omega)

theorem list_take_head? {α : Type} :
    ∀ (L : List α) (k : Nat), 0 < k → (L.take k).head? = L.head?
  | [], _, _ => by simp
  | _ :: _, _ + 1, _ => rfl

theorem list_take_getLast? {α : Type} :
    ∀ (L : List α) (t : Nat) (ht : t < L.length), (L.take (t + 1)).getLast? = some L[t]
  | [], _, ht => by simp at ht
  | _ :: _, 0, _ => rfl
  | a :: tl, t + 1, ht => by
    have hlt : t < tl.length := by simp at ht; omega
    have hne : tl.take (t + 1) ≠ [] :=
      list_take_ne_nil tl (t + 1) (by intro he; rw [he] at hlt; simp at hlt) (by omega)
    change (a :: tl.take (t + 1)).getLast? = some (tl[t]'hlt)
    rw [list_getLast?_cons_of_ne_nil a hne]
    exact list_take_getLast? tl t hlt

theorem list_mem_of_drop {α : Type} : ∀ (L : List α) (t : Nat) {x : α}, x ∈ L.drop t → x ∈ L
  | [], _, _, h => by simp at h
  | L, 0, _, h => h
  | a :: tl, t + 1, _, h => List.Mem.tail a (list_mem_of_drop tl t h)

theorem list_mem_of_take {α : Type} : ∀ (L : List α) (k : Nat) {x : α}, x ∈ L.take k → x ∈ L
  | _, 0, _, h => by simp at h
  | [], _, _, h => by simp at h
  | a :: tl, k + 1, _, h => by
    cases h with
    | head _ => exact List.Mem.head _
    | tail _ h' => exact List.Mem.tail a (list_mem_of_take tl k h')

def IsBridgePath {W H : Nat} (Q S1 S2 : Fin W × Fin H → Bool) (π : List (Fin W × Fin H)) : Prop :=
  2 ≤ π.length ∧
  ListAdj PixelAdj π ∧
  (∀ w ∈ π, Q w = true) ∧
  (∃ w0, π.head? = some w0 ∧ S1 w0 = true) ∧
  (∃ wl, π.getLast? = some wl ∧ S2 wl = true)

theorem pixelPath_to_list {W H : Nat} {Q : Fin W × Fin H → Bool} {u v : Fin W × Fin H}
    (hp : PixelPath Q u v) :
    ∃ L : List (Fin W × Fin H), L ≠ [] ∧ L.head? = some u ∧ L.getLast? = some v ∧
      ListAdj PixelAdj L ∧ (∀ w ∈ L, Q w = true) := by
  induction hp with
  | refl p hpq =>
    refine ⟨[p], List.cons_ne_nil _ _, rfl, rfl, ListAdj.singleton p, fun w hw => ?_⟩
    rcases List.mem_singleton.mp hw with rfl; exact hpq
  | @step a b _ hp hadj hqr ih =>
    rcases ih with ⟨L, hne, hhead, hlast, hAdj, hQ⟩
    cases L with
    | nil => exact absurd rfl hne
    | cons b' tl =>
      have hbeq : b' = b := Option.some.inj hhead
      refine ⟨a :: b' :: tl, List.cons_ne_nil _ _, rfl, ?_, ListAdj.cons a b' tl (hbeq ▸ hadj) hAdj, fun w hw => ?_⟩
      · simpa [List.getLast?] using hlast
      · cases hw with
        | head _ => exact hp
        | tail _ hw' => exact hQ w hw'

theorem exists_min_bridgePath {W H : Nat} (Q S1 S2 : Fin W × Fin H → Bool)
    (hDisj : ∀ w, ¬ (S1 w = true ∧ S2 w = true))
    {u0 v0 : Fin W × Fin H} (huQ : Q u0 = true) (hvQ : Q v0 = true)
    (huS1 : S1 u0 = true) (hvS2 : S2 v0 = true)
    (hRect : ∀ a b, Q a = true → Q b = true → PixelPath Q a b) :
    ∃ π : List (Fin W × Fin H), IsBridgePath Q S1 S2 π ∧
      (∀ π' : List (Fin W × Fin H), IsBridgePath Q S1 S2 π' → π.length ≤ π'.length) := by
  rcases pixelPath_to_list (hRect u0 v0 huQ hvQ) with ⟨L0, hne, hhead, hlast, hAdj, hQ⟩
  have hlen2 : 2 ≤ L0.length := by
    cases L0 with
    | nil => exact absurd rfl hne
    | cons a tl =>
      cases tl with
      | nil =>
        have ha : a = u0 := Option.some.inj hhead
        have hb : a = v0 := Option.some.inj hlast
        exact absurd ⟨huS1, (ha.symm.trans hb) ▸ hvS2⟩ (hDisj u0)
      | cons _ _ => simp
  have hEx0 : ∃ n, ∃ π, IsBridgePath Q S1 S2 π ∧ π.length = n :=
    ⟨L0.length, L0, ⟨hlen2, hAdj, hQ, ⟨u0, hhead, huS1⟩, ⟨v0, hlast, hvS2⟩⟩, rfl⟩
  rcases hEx0 with ⟨n0, hn0⟩
  rcases exists_min_nat (P := fun n => ∃ π, IsBridgePath Q S1 S2 π ∧ π.length = n) n0 hn0 with ⟨m, ⟨π, hπ, rfl⟩, hmin⟩
  refine ⟨π, hπ, fun π' hπ' => ?_⟩
  apply Classical.byContradiction
  intro hlt
  have hlt' : π'.length < π.length := by omega
  exact hmin π'.length hlt' ⟨π', hπ', rfl⟩

section
open Classical

noncomputable def bridgeIntMask {W H : Nat} (π : List (Fin W × Fin H)) (p : Fin W × Fin H) : Bool :=
  decide (∃ t : Nat, 1 ≤ t ∧ t + 1 < π.length ∧ π[t]? = some p)

theorem bridgeIntMask_iff {W H : Nat} (π : List (Fin W × Fin H)) (p : Fin W × Fin H) :
    bridgeIntMask π p = true ↔ ∃ t : Nat, 1 ≤ t ∧ t + 1 < π.length ∧ π[t]? = some p :=
  decide_eq_true_iff

theorem bridgeInt_in_Q {W H : Nat} {Q S1 S2 : Fin W × Fin H → Bool} {π : List (Fin W × Fin H)}
    (hπ : IsBridgePath Q S1 S2 π) {p : Fin W × Fin H} (hp : bridgeIntMask π p = true) :
    Q p = true := by
  rcases (bridgeIntMask_iff π p).mp hp with ⟨t, _, _, ht⟩
  exact hπ.2.2.1 p (List.mem_of_getElem? ht)

theorem bridgeInt_disjoint_S2 {W H : Nat} {Q S1 S2 : Fin W × Fin H → Bool}
    {π : List (Fin W × Fin H)} (hπ : IsBridgePath Q S1 S2 π)
    (hMin : ∀ π', IsBridgePath Q S1 S2 π' → π.length ≤ π'.length)
    {p : Fin W × Fin H} (hpB : bridgeIntMask π p = true) (hpS2 : S2 p = true) : False := by
  rcases (bridgeIntMask_iff π p).mp hpB with ⟨t, ht1, ht2, hpt⟩
  have ht_lt : t < π.length := by omega
  have hpt_eq : π[t] = p := Option.some.inj (by simpa [List.getElem?_eq_getElem ht_lt] using hpt)
  let π' := π.take (t + 1)
  have hlen_eq : π'.length = t + 1 := by
    dsimp [π']; rw [List.length_take, Nat.min_eq_left (by omega)]
  have hlen : 2 ≤ π'.length := by omega
  have hTake : IsBridgePath Q S1 S2 π' :=
    ⟨hlen, listAdj_take (t + 1) hπ.2.1,
     fun w hw => hπ.2.2.1 w (list_mem_of_take π (t + 1) hw),
     let ⟨w0, hw0, hS1⟩ := hπ.2.2.2.1
     ⟨w0, (list_take_head? π (t + 1) (by omega)).trans hw0, hS1⟩,
     ⟨p, hpt_eq ▸ list_take_getLast? π t ht_lt, hpS2⟩⟩
  have hle := hMin π' hTake
  omega

theorem bridge_prefix_pixelPath {W H : Nat} {π : List (Fin W × Fin H)}
    (hAdj : ListAdj PixelAdj π) (_hlen : 2 ≤ π.length)
    {M : Fin W × Fin H → Bool}
    (hHeadM : ∀ w0, π.head? = some w0 → M w0 = true)
    (hIntM : ∀ t : Nat, 1 ≤ t → t + 1 < π.length → (ht : t < π.length) → M (π[t]) = true) :
    ∀ u : Nat, (hu : u + 1 < π.length) → ∀ w0, π.head? = some w0 →
      PixelPath M w0 (π[u]'(by omega)) := by
  intro u
  induction u with
  | zero =>
    intro hu w0 hw0
    have h0eq : π[0]'(by omega) = w0 := by
      cases π with
      | nil => simp at hu
      | cons a tl => exact Option.some.inj hw0
    rw [h0eq]
    exact PixelPath.refl w0 (hHeadM w0 hw0)
  | succ k ih =>
    intro hu w0 hw0
    have hk_path : PixelPath M w0 (π[k]'(by omega)) := ih (by omega) w0 hw0
    have hMk : M (π[k]'(by omega)) = true := by
      by_cases hk0 : k = 0
      · subst hk0
        cases π with
        | nil => simp at hu
        | cons a tl => exact hHeadM a rfl
      · exact hIntM k (by omega) (by omega) (by omega)
    have hMsucc : M (π[k + 1]'(by omega)) = true :=
      hIntM (k + 1) (by omega) hu (by omega)
    exact pixelPath_trans hk_path
      (PixelPath.step hMk (listAdj_getElem hAdj k (by omega)) (PixelPath.refl _ hMsucc))

/-- Opaque intermediate package bundling grid boxes & masks so Lean avoids unfolding `Classical.choose` chains. -/
structure GridSetup (m : Spec.Map) (D : DedupReps m) where
  BB        : BoundaryBoxes m D
  N         : Nat
  Xmin      : Int
  Ymin      : Int
  W         : Nat
  H         : Nat
  W_pos     : 0 < W
  H_pos     : 0 < H
  basePx    : Fin D.k → Fin W × Fin H
  P_mask    : Fin D.k → Fin W × Fin H → Bool
  Q_mask    : Fin BB.adjPairs.length → Fin W × Fin H → Bool
  P_base    : ∀ r, P_mask r (basePx r) = true
  P_conn    : ∀ r p, P_mask r p = true → PixelPath (P_mask r) (basePx r) p
  P_disj    : ∀ r s : Fin D.k, r ≠ s → ∀ p, ¬ (P_mask r p = true ∧ P_mask s p = true)
  PQ_disj   : ∀ (t : Fin D.k) (i : Fin BB.adjPairs.length),
                t ≠ (BB.adjPairs[i]).1 → t ≠ (BB.adjPairs[i]).2 →
                ∀ p, ¬ (P_mask t p = true ∧ Q_mask i p = true)
  QQ_disj   : ∀ (i j : Fin BB.adjPairs.length), i ≠ j →
                ∀ p, ¬ (Q_mask i p = true ∧ Q_mask j p = true)
  Q_rect    : ∀ (i : Fin BB.adjPairs.length) a b,
                Q_mask i a = true → Q_mask i b = true → PixelPath (Q_mask i) a b
  Q_wit1    : ∀ i : Fin BB.adjPairs.length,
                ∃ u, P_mask (BB.adjPairs[i]).1 u = true ∧ Q_mask i u = true
  Q_wit2    : ∀ i : Fin BB.adjPairs.length,
                ∃ v, P_mask (BB.adjPairs[i]).2 v = true ∧ Q_mask i v = true

noncomputable def mkGridSetup {m : Spec.Map} (hm : Spec.SimpleMap m)
    (D : DedupReps m) (hkPos : 0 < D.k) : GridSetup m D := by
  let BB := buildBoundaryBoxes hm D
  let adjPairs := BB.adjPairs
  let Q_box := BB.Q
  let baseBox : Fin D.k → DyadicBox := fun r =>
    Classical.choose (exists_safe_dyadicBox_of_isOpen (hm.isOpen (D.reps r)) (D.rep_in r))
  have hbaseBox : ∀ r, (baseBox r).openRect (D.reps r) ∧ ∀ w, (baseBox r).closedRect w → m (D.reps r) w :=
    fun r => Classical.choose_spec (exists_safe_dyadicBox_of_isOpen (hm.isOpen (D.reps r)) (D.rep_in r))
  let qWit1 : Fin adjPairs.length → Spec.Point := fun i => Classical.choose (BB.Q_hits i).1
  have hqWit1 : ∀ i, (Q_box i).openRect (qWit1 i) ∧ m (D.reps (adjPairs[i]).1) (qWit1 i) :=
    fun i => Classical.choose_spec (BB.Q_hits i).1
  let qWit2 : Fin adjPairs.length → Spec.Point := fun i => Classical.choose (BB.Q_hits i).2
  have hqWit2 : ∀ i, (Q_box i).openRect (qWit2 i) ∧ m (D.reps (adjPairs[i]).2) (qWit2 i) :=
    fun i => Classical.choose_spec (BB.Q_hits i).2
  let endBox1 : Fin adjPairs.length → DyadicBox := fun i =>
    Classical.choose (exists_safe_dyadicBox_of_isOpen
      (isOpen_inter (hm.isOpen (D.reps (adjPairs[i]).1)) (Q_box i).openRect_isOpen)
      ⟨(hqWit1 i).2, (hqWit1 i).1⟩)
  have hendBox1 : ∀ i, (endBox1 i).openRect (qWit1 i) ∧
      ∀ w, (endBox1 i).closedRect w → m (D.reps (adjPairs[i]).1) w ∧ (Q_box i).openRect w :=
    fun i => Classical.choose_spec (exists_safe_dyadicBox_of_isOpen
      (isOpen_inter (hm.isOpen (D.reps (adjPairs[i]).1)) (Q_box i).openRect_isOpen)
      ⟨(hqWit1 i).2, (hqWit1 i).1⟩)
  let endBox2 : Fin adjPairs.length → DyadicBox := fun i =>
    Classical.choose (exists_safe_dyadicBox_of_isOpen
      (isOpen_inter (hm.isOpen (D.reps (adjPairs[i]).2)) (Q_box i).openRect_isOpen)
      ⟨(hqWit2 i).2, (hqWit2 i).1⟩)
  have hendBox2 : ∀ i, (endBox2 i).openRect (qWit2 i) ∧
      ∀ w, (endBox2 i).closedRect w → m (D.reps (adjPairs[i]).2) w ∧ (Q_box i).openRect w :=
    fun i => Classical.choose_spec (exists_safe_dyadicBox_of_isOpen
      (isOpen_inter (hm.isOpen (D.reps (adjPairs[i]).2)) (Q_box i).openRect_isOpen)
      ⟨(hqWit2 i).2, (hqWit2 i).1⟩)
  let path1 : Fin adjPairs.length → List DyadicBox := fun i =>
    Classical.choose (exists_safe_box_chain (hm.isOpen _) (hm.isConnected _) (D.rep_in (adjPairs[i]).1) (hqWit1 i).2)
  have hpath1 : ∀ i, SafeBoxPath (m (D.reps (adjPairs[i]).1)) (D.reps (adjPairs[i]).1) (qWit1 i) (path1 i) :=
    fun i => Classical.choose_spec (exists_safe_box_chain (hm.isOpen _) (hm.isConnected _) (D.rep_in (adjPairs[i]).1) (hqWit1 i).2)
  let path2 : Fin adjPairs.length → List DyadicBox := fun i =>
    Classical.choose (exists_safe_box_chain (hm.isOpen _) (hm.isConnected _) (D.rep_in (adjPairs[i]).2) (hqWit2 i).2)
  have hpath2 : ∀ i, SafeBoxPath (m (D.reps (adjPairs[i]).2)) (D.reps (adjPairs[i]).2) (qWit2 i) (path2 i) :=
    fun i => Classical.choose_spec (exists_safe_box_chain (hm.isOpen _) (hm.isConnected _) (D.rep_in (adjPairs[i]).2) (hqWit2 i).2)
  let chain1 : Fin adjPairs.length → List DyadicBox := fun i =>
    baseBox (adjPairs[i]).1 :: (path1 i ++ [endBox1 i])
  let chain2 : Fin adjPairs.length → List DyadicBox := fun i =>
    baseBox (adjPairs[i]).2 :: (path2 i ++ [endBox2 i])
  have hchain1_valid : ∀ i, DyadicBoxChain (chain1 i) := fun i => by
    have hp := hpath1 i
    have hApp : DyadicBoxChain (path1 i ++ [endBox1 i]) :=
      dyadicBoxChain_append_single hp.1 (fun Bl hBl => ⟨qWit1 i, hp.2.2.2 Bl hBl, (hendBox1 i).1⟩)
    have hne : path1 i ≠ [] := dyadicBoxChain_ne_nil hp.1
    cases hP : path1 i with
    | nil => exact absurd hP hne
    | cons B0 tl =>
      dsimp only [chain1]; rw [hP, List.cons_append]
      exact DyadicBoxChain.cons (baseBox (adjPairs[i]).1) B0 (tl ++ [endBox1 i])
        ⟨D.reps (adjPairs[i]).1, (hbaseBox _).1, hp.2.2.1 B0 (by simp [hP])⟩
        (by simpa [hP] using hApp)
  have hchain2_valid : ∀ i, DyadicBoxChain (chain2 i) := fun i => by
    have hp := hpath2 i
    have hApp : DyadicBoxChain (path2 i ++ [endBox2 i]) :=
      dyadicBoxChain_append_single hp.1 (fun Bl hBl => ⟨qWit2 i, hp.2.2.2 Bl hBl, (hendBox2 i).1⟩)
    have hne : path2 i ≠ [] := dyadicBoxChain_ne_nil hp.1
    cases hP : path2 i with
    | nil => exact absurd hP hne
    | cons B0 tl =>
      dsimp only [chain2]; rw [hP, List.cons_append]
      exact DyadicBoxChain.cons (baseBox (adjPairs[i]).2) B0 (tl ++ [endBox2 i])
        ⟨D.reps (adjPairs[i]).2, (hbaseBox _).1, hp.2.2.1 B0 (by simp [hP])⟩
        (by simpa [hP] using hApp)
  let regBoxes : Fin D.k → List DyadicBox := fun r =>
    [baseBox r] ++
    ((listFin adjPairs.length).filterMap fun i =>
      if (adjPairs[i]).1 = r then some (chain1 i)
      else if (adjPairs[i]).2 = r then some (chain2 i)
      else none).flatten
  have hbase_mem : ∀ r, baseBox r ∈ regBoxes r := fun r =>
    List.mem_append_left _ (List.Mem.head [])
  have hregBoxes_safe : ∀ r B, B ∈ regBoxes r → ∀ w, B.closedRect w → m (D.reps r) w := by
    intro r B hB w hw
    rcases List.mem_append.mp hB with hB0 | hBtail
    · rcases List.mem_singleton.mp hB0 with rfl
      exact (hbaseBox r).2 w hw
    · rw [List.mem_flatten] at hBtail
      rcases hBtail with ⟨C, hC, hBC⟩
      rw [List.mem_filterMap] at hC
      rcases hC with ⟨i, _, hEq⟩
      by_cases h1 : (adjPairs[i]).1 = r
      · simp only [h1, ↓reduceIte] at hEq
        cases Option.some.inj hEq
        rcases hBC with _ | _
        · exact h1 ▸ (hbaseBox (adjPairs[i]).1).2 w hw
        · rename_i htail
          rcases List.mem_append.mp htail with hp1 | hp2
          · exact h1 ▸ (hpath1 i).2.1 B hp1 w hw
          · rcases List.mem_singleton.mp hp2 with rfl
            exact h1 ▸ ((hendBox1 i).2 w hw).1
      · simp only [h1, ↓reduceIte] at hEq
        by_cases h2 : (adjPairs[i]).2 = r
        · simp only [h2, ↓reduceIte] at hEq
          cases Option.some.inj hEq
          rcases hBC with _ | _
          · exact h2 ▸ (hbaseBox (adjPairs[i]).2).2 w hw
          · rename_i htail
            rcases List.mem_append.mp htail with hp1 | hp2
            · exact h2 ▸ (hpath2 i).2.1 B hp1 w hw
            · rcases List.mem_singleton.mp hp2 with rfl
              exact h2 ▸ ((hendBox2 i).2 w hw).1
        · simp only [h2, ↓reduceIte] at hEq; cases hEq
  let allBoxes : List DyadicBox :=
    ((listFin D.k).flatMap regBoxes) ++ ((listFin adjPairs.length).map Q_box)
  have hreg_sub_all : ∀ r B, B ∈ regBoxes r → B ∈ allBoxes := fun r B hB =>
    List.mem_append_left _ (List.mem_flatMap.mpr ⟨r, mem_listFin r, hB⟩)
  have hQ_sub_all : ∀ i, Q_box i ∈ allBoxes := fun i =>
    List.mem_append_right _ (List.mem_map_of_mem (mem_listFin i))
  let N := maxScale allBoxes
  let Xmin := minScaledX1 N allBoxes
  let Xmax := maxScaledX2 N allBoxes
  let Ymin := minScaledY1 N allBoxes
  let Ymax := maxScaledY2 N allBoxes
  have hB_bounds : ∀ B ∈ allBoxes,
      Xmin ≤ scaledX1 N B ∧ scaledX2 N B ≤ Xmax ∧ Ymin ≤ scaledY1 N B ∧ scaledY2 N B ≤ Ymax :=
    fun B hB => ⟨minScaledX1_le hB, le_maxScaledX2 hB, minScaledY1_le hB, le_maxScaledY2 hB⟩
  have hXY_lt : Xmin < Xmax ∧ Ymin < Ymax := by
    have h0 := hB_bounds _ (hreg_sub_all ⟨0, hkPos⟩ _ (hbase_mem _))
    exact ⟨Int.lt_of_le_of_lt h0.1 (Int.lt_of_lt_of_le (scaledX_lt N _) h0.2.1),
           Int.lt_of_le_of_lt h0.2.2.1 (Int.lt_of_lt_of_le (scaledY_lt N _) h0.2.2.2)⟩
  let W : Nat := Int.toNat (Xmax - Xmin)
  let H : Nat := Int.toNat (Ymax - Ymin)
  have hWpos : 0 < W := by dsimp [W]; omega
  have hHpos : 0 < H := by dsimp [H]; omega
  have hBox_in_bounds : ∀ B ∈ allBoxes,
      Xmin ≤ scaledX1 N B ∧ scaledX2 N B - Xmin ≤ (W : Int) ∧
      Ymin ≤ scaledY1 N B ∧ scaledY2 N B - Ymin ≤ (H : Int) := by
    intro B hB
    have hb := hB_bounds B hB
    exact ⟨hb.1, by dsimp [W]; omega, hb.2.2.1, by dsimp [H]; omega⟩
  have hAllBounds : ∀ B ∈ allBoxes, B.s ≤ N ∧
      Xmin ≤ scaledX1 N B ∧ scaledX2 N B - Xmin ≤ (W : Int) ∧
      Ymin ≤ scaledY1 N B ∧ scaledY2 N B - Ymin ≤ (H : Int) :=
    fun B hB => ⟨maxScale_ge hB, hBox_in_bounds B hB⟩
  let pMask : DyadicBox → Fin W × Fin H → Bool := boxPixelMask N Xmin Ymin W H
  let P_mask : Fin D.k → Fin W × Fin H → Bool := fun r p => (regBoxes r).any (fun B => pMask B p)
  have hP_iff : ∀ r p, P_mask r p = true ↔ ∃ B ∈ regBoxes r, pMask B p = true := by
    intro r p; simp [P_mask, List.any_eq_true]
  let basePx : Fin D.k → Fin W × Fin H := fun r =>
    Classical.choose (box_has_pixel
      (hBox_in_bounds _ (hreg_sub_all r _ (hbase_mem r))).1
      (hBox_in_bounds _ (hreg_sub_all r _ (hbase_mem r))).2.1
      (hBox_in_bounds _ (hreg_sub_all r _ (hbase_mem r))).2.2.1
      (hBox_in_bounds _ (hreg_sub_all r _ (hbase_mem r))).2.2.2)
  have hbasePx : ∀ r, pMask (baseBox r) (basePx r) = true := fun r =>
    Classical.choose_spec (box_has_pixel
      (hBox_in_bounds _ (hreg_sub_all r _ (hbase_mem r))).1
      (hBox_in_bounds _ (hreg_sub_all r _ (hbase_mem r))).2.1
      (hBox_in_bounds _ (hreg_sub_all r _ (hbase_mem r))).2.2.1
      (hBox_in_bounds _ (hreg_sub_all r _ (hbase_mem r))).2.2.2)
  have hP_disj : ∀ r s : Fin D.k, r ≠ s → ∀ p, ¬ (P_mask r p = true ∧ P_mask s p = true) := by
    intro r s hrs p ⟨hpr, hps⟩
    rcases (hP_iff r p).mp hpr with ⟨Br, hBr, hpBr⟩
    rcases (hP_iff s p).mp hps with ⟨Bs, hBs, hpBs⟩
    have hNr : Br.s ≤ N := maxScale_ge (hreg_sub_all r Br hBr)
    have hNs : Bs.s ≤ N := maxScale_ge (hreg_sub_all s Bs hBs)
    have hDisjClosed : ∀ w, ¬ (Br.closedRect w ∧ Bs.closedRect w) := fun w ⟨hwr, hws⟩ =>
      D.rep_disj r s hrs (hm.trans _ w _ (hregBoxes_safe r Br hBr w hwr)
        (hm.symm _ w (hregBoxes_safe s Bs hBs w hws)))
    exact (disjoint_closed_boxes_pixels_separated hNr hNs hDisjClosed hpBr hpBs).1 rfl
  refine {
    BB := BB, N := N, Xmin := Xmin, Ymin := Ymin, W := W, H := H, W_pos := hWpos, H_pos := hHpos,
    basePx := basePx, P_mask := P_mask, Q_mask := fun i => pMask (Q_box i),
    P_base := fun r => (hP_iff r _).mpr ⟨baseBox r, hbase_mem r, hbasePx r⟩,
    P_conn := (by
      intro r p hp
      rcases (hP_iff r p).mp hp with ⟨B, hB, hpB⟩
      rcases List.mem_append.mp hB with hB0 | hBtail
      · rcases List.mem_singleton.mp hB0 with rfl
        have hb := hBox_in_bounds _ (hreg_sub_all r _ (hbase_mem r))
        exact pixelPath_mono (fun x hx => (hP_iff r x).mpr ⟨_, hbase_mem r, hx⟩)
          (pixelPath_in_box hb.2.1 hb.2.2.2 (hbasePx r) hpB)
      · rw [List.mem_flatten] at hBtail
        rcases hBtail with ⟨C, hC, hBC⟩
        rw [List.mem_filterMap] at hC
        rcases hC with ⟨i, _, hEq⟩
        have hC_sub_reg : ∀ X ∈ C, X ∈ regBoxes r := fun X hX =>
          List.mem_append_right _ (List.mem_flatten.mpr ⟨C, List.mem_filterMap.mpr ⟨i, mem_listFin i, hEq⟩, hX⟩)
        by_cases h1 : (adjPairs[i]).1 = r
        · simp only [h1, ↓reduceIte] at hEq
          cases Option.some.inj hEq
          exact boxChain_pixelPath (P_mask r) allBoxes hAllBounds (hchain1_valid i)
            (fun X hX => hreg_sub_all r X (hC_sub_reg X hX))
            (fun X hX x hx => (hP_iff r x).mpr ⟨X, hC_sub_reg X hX, hx⟩)
            (baseBox r) (by simp only [chain1, List.head?]; exact congrArg (fun x => some (baseBox x)) h1)
            (basePx r) (hbasePx r) B hBC p hpB
        · simp only [h1, ↓reduceIte] at hEq
          by_cases h2 : (adjPairs[i]).2 = r
          · simp only [h2, ↓reduceIte] at hEq
            cases Option.some.inj hEq
            exact boxChain_pixelPath (P_mask r) allBoxes hAllBounds (hchain2_valid i)
              (fun X hX => hreg_sub_all r X (hC_sub_reg X hX))
              (fun X hX x hx => (hP_iff r x).mpr ⟨X, hC_sub_reg X hX, hx⟩)
              (baseBox r) (by simp only [chain2, List.head?]; exact congrArg (fun x => some (baseBox x)) h2)
              (basePx r) (hbasePx r) B hBC p hpB
          · simp only [h2, ↓reduceIte] at hEq; cases hEq),
    P_disj := hP_disj,
    PQ_disj := fun t i h1 h2 p ⟨hpt, hpQ⟩ => by
      rcases (hP_iff t p).mp hpt with ⟨Bt, hBt, hpBt⟩
      have hNt : Bt.s ≤ N := maxScale_ge (hreg_sub_all t Bt hBt)
      have hNQ : (Q_box i).s ≤ N := maxScale_ge (hQ_sub_all i)
      have hDisjClosed : ∀ w, ¬ (Bt.closedRect w ∧ (Q_box i).closedRect w) := fun w ⟨hwt, hwQ⟩ =>
        BB.Q_avoid i w hwQ t h1 h2 (hregBoxes_safe t Bt hBt w hwt)
      exact (disjoint_closed_boxes_pixels_separated hNt hNQ hDisjClosed hpBt hpQ).1 rfl,
    QQ_disj := fun i j hij p ⟨hpi, hpj⟩ =>
      (disjoint_closed_boxes_pixels_separated (maxScale_ge (hQ_sub_all i)) (maxScale_ge (hQ_sub_all j))
        (BB.Q_disj i j hij) hpi hpj).1 rfl,
    Q_rect := fun i a b ha hb =>
      let hbnds := hBox_in_bounds _ (hQ_sub_all i)
      pixelPath_in_box hbnds.2.1 hbnds.2.2.2 ha hb,
    Q_wit1 := fun i => by
      have he1_all : endBox1 i ∈ allBoxes := by
        apply hreg_sub_all (adjPairs[i]).1
        refine List.mem_append_right _ (List.mem_flatten.mpr ⟨chain1 i, List.mem_filterMap.mpr ?_, ?_⟩)
        · exact ⟨i, mem_listFin i, by simp⟩
        · simp [chain1]
      have he1_reg : endBox1 i ∈ regBoxes (adjPairs[i]).1 := by
        refine List.mem_append_right _ (List.mem_flatten.mpr ⟨chain1 i, List.mem_filterMap.mpr ?_, ?_⟩)
        · exact ⟨i, mem_listFin i, by simp⟩
        · simp [chain1]
      have hb1 := hBox_in_bounds _ he1_all
      rcases box_has_pixel hb1.1 hb1.2.1 hb1.2.2.1 hb1.2.2.2 with ⟨u0, hu0⟩
      exact ⟨u0, (hP_iff _ _).mpr ⟨_, he1_reg, hu0⟩,
        box_subset_open_pixelMask (maxScale_ge he1_all) (maxScale_ge (hQ_sub_all i))
          (fun w hw => ((hendBox1 i).2 w hw).2) u0 hu0⟩,
    Q_wit2 := fun i => by
      have hlt := (BB.adj_prop _ (List.getElem_mem i.isLt)).1
      have hne : (adjPairs[i]).1 ≠ (adjPairs[i]).2 := fun h =>
        Nat.ne_of_lt hlt (congrArg Fin.val h)
      have he2_all : endBox2 i ∈ allBoxes := by
        apply hreg_sub_all (adjPairs[i]).2
        refine List.mem_append_right _ (List.mem_flatten.mpr ⟨chain2 i, List.mem_filterMap.mpr ?_, ?_⟩)
        · exact ⟨i, mem_listFin i, by rw [if_neg' hne, if_pos' rfl]⟩
        · simp [chain2]
      have he2_reg : endBox2 i ∈ regBoxes (adjPairs[i]).2 := by
        refine List.mem_append_right _ (List.mem_flatten.mpr ⟨chain2 i, List.mem_filterMap.mpr ?_, ?_⟩)
        · exact ⟨i, mem_listFin i, by rw [if_neg' hne, if_pos' rfl]⟩
        · simp [chain2]
      have hb2 := hBox_in_bounds _ he2_all
      rcases box_has_pixel hb2.1 hb2.2.1 hb2.2.2.1 hb2.2.2.2 with ⟨v0, hv0⟩
      exact ⟨v0, (hP_iff _ _).mpr ⟨_, he2_reg, hv0⟩,
        box_subset_open_pixelMask (maxScale_ge he2_all) (maxScale_ge (hQ_sub_all i))
          (fun w hw => ((hendBox2 i).2 w hw).2) v0 hv0⟩ }

noncomputable def bridgePathSpec {m : Spec.Map} {D : DedupReps m} (G : GridSetup m D)
    (i : Fin G.BB.adjPairs.length) :
    { π : List (Fin G.W × Fin G.H) //
      IsBridgePath (G.Q_mask i) (G.P_mask (G.BB.adjPairs[i]).1) (G.P_mask (G.BB.adjPairs[i]).2) π ∧
      ∀ π', IsBridgePath (G.Q_mask i) (G.P_mask (G.BB.adjPairs[i]).1) (G.P_mask (G.BB.adjPairs[i]).2) π' →
        π.length ≤ π'.length } :=
  have hEx : ∃ π,
      IsBridgePath (G.Q_mask i) (G.P_mask (G.BB.adjPairs[i]).1) (G.P_mask (G.BB.adjPairs[i]).2) π ∧
      ∀ π', IsBridgePath (G.Q_mask i) (G.P_mask (G.BB.adjPairs[i]).1) (G.P_mask (G.BB.adjPairs[i]).2) π' →
        π.length ≤ π'.length := by
    have hlt := (G.BB.adj_prop _ (List.getElem_mem i.isLt)).1
    have hne : (G.BB.adjPairs[i]).1 ≠ (G.BB.adjPairs[i]).2 := fun h =>
      Nat.ne_of_lt hlt (congrArg Fin.val h)
    rcases G.Q_wit1 i with ⟨u0, huP, huQ⟩
    rcases G.Q_wit2 i with ⟨v0, hvP, hvQ⟩
    exact exists_min_bridgePath (G.Q_mask i) (G.P_mask (G.BB.adjPairs[i]).1) (G.P_mask (G.BB.adjPairs[i]).2)
      (G.P_disj _ _ hne) huQ hvQ huP hvP (G.Q_rect i)
  ⟨Classical.choose hEx, Classical.choose_spec hEx⟩

noncomputable def buildDiscretization {m : Spec.Map} {n : Nat}
    (hm : Spec.SimpleMap m) (hFin : Spec.AtMostRegions n m) : FinitePixelMap m := by
  let D := mkDedupReps hm hFin
  by_cases hk0 : D.k = 0
  · refine {
      k := 0, W := 1, H := 1, W_pos := Nat.zero_lt_one, H_pos := Nat.zero_lt_one,
      reps := fun r => Fin.elim0 (hk0 ▸ r),
      rep_in := fun r => Fin.elim0 (hk0 ▸ r),
      rep_surj := fun z hz => by rcases D.rep_surj z hz with ⟨r, _⟩; exact Fin.elim0 (hk0 ▸ r),
      rep_disj := fun r => Fin.elim0 (hk0 ▸ r),
      matte := fun r => Fin.elim0 (hk0 ▸ r),
      matte_nonempty := fun r => Fin.elim0 (hk0 ▸ r),
      matte_conn := fun r => Fin.elim0 (hk0 ▸ r),
      matte_disj := fun r => Fin.elim0 (hk0 ▸ r),
      matte_adj := fun r => Fin.elim0 (hk0 ▸ r) }
  · have hkPos : 0 < D.k := Nat.pos_of_ne_zero hk0
    let G := mkGridSetup hm D hkPos
    let matte : Fin D.k → Fin G.W × Fin G.H → Bool := fun r p =>
      G.P_mask r p ||
        (listFin G.BB.adjPairs.length).any (fun i =>
          decide ((G.BB.adjPairs[i]).1 = r) && bridgeIntMask (bridgePathSpec G i).val p)
    have hP_sub_matte : ∀ r p, G.P_mask r p = true → matte r p = true := fun r p hp => by
      simp [matte, hp]
    have hbridge_sub_matte : ∀ (i : Fin G.BB.adjPairs.length) p,
        bridgeIntMask (bridgePathSpec G i).val p = true → matte (G.BB.adjPairs[i]).1 p = true := fun i p hp => by
      simp only [matte, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      exact Or.inr ⟨i, mem_listFin i, rfl, hp⟩
    have hmatte_iff : ∀ r p, matte r p = true ↔
        G.P_mask r p = true ∨ ∃ i : Fin G.BB.adjPairs.length,
          (G.BB.adjPairs[i]).1 = r ∧ bridgeIntMask (bridgePathSpec G i).val p = true := by
      intro r p
      simp only [matte, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨fun h => h.elim Or.inl (fun ⟨i, _, h1, hb⟩ => Or.inr ⟨i, h1, hb⟩),
             fun h => h.elim Or.inl (fun ⟨i, h1, hb⟩ => Or.inr ⟨i, mem_listFin i, h1, hb⟩)⟩
    refine {
      k := D.k, W := G.W, H := G.H, W_pos := G.W_pos, H_pos := G.H_pos,
      reps := D.reps, rep_in := D.rep_in, rep_surj := D.rep_surj, rep_disj := D.rep_disj,
      matte := matte,
      matte_nonempty := fun r => ⟨G.basePx r, hP_sub_matte r _ (G.P_base r)⟩,
      matte_conn := fun r p q hp hq => by
        have hToBase : ∀ x, matte r x = true → PixelPath (matte r) (G.basePx r) x := by
          intro x hx
          rcases (hmatte_iff r x).mp hx with hxP | ⟨i, hir, hxb⟩
          · exact pixelPath_mono (hP_sub_matte r) (G.P_conn r x hxP)
          · let π := (bridgePathSpec G i).val
            have hπ := (bridgePathSpec G i).property.1
            rcases (bridgeIntMask_iff π x).mp hxb with ⟨t, ht1, ht2, hxt⟩
            have ht_lt : t < π.length := by omega
            have hx_eq : π[t] = x := Option.some.inj (by simpa [List.getElem?_eq_getElem ht_lt] using hxt)
            rcases hπ.2.2.2.1 with ⟨w0, hw0, hS1w0⟩
            have hBaseToW0 : PixelPath (matte r) (G.basePx r) w0 :=
              pixelPath_mono (hP_sub_matte r) (G.P_conn r w0 (hir ▸ hS1w0))
            have hW0ToX : PixelPath (matte r) w0 x := by
              rw [← hx_eq]
              refine bridge_prefix_pixelPath hπ.2.1 hπ.1
                (fun w hw => hP_sub_matte r w (hir ▸ (Option.some.inj (hw0.symm.trans hw) ▸ hS1w0)))
                (fun k hk1 hk2 hklt => by
                  rw [← hir]
                  exact hbridge_sub_matte i _ ((bridgeIntMask_iff π _).mpr
                    ⟨k, hk1, hk2, List.getElem?_eq_getElem hklt⟩))
                t ht2 w0 hw0
            exact pixelPath_trans hBaseToW0 hW0ToX
        exact pixelPath_trans (pixelPath_symm (hToBase p hp)) (hToBase q hq),
      matte_disj := fun r s hrs p ⟨hpr, hps⟩ => by
        rcases (hmatte_iff r p).mp hpr with hprP | ⟨i, hir, hpiB⟩ <;>
        rcases (hmatte_iff s p).mp hps with hpsP | ⟨j, hjs, hpjB⟩
        · exact G.P_disj r s hrs p ⟨hprP, hpsP⟩
        · have hpQ := bridgeInt_in_Q (bridgePathSpec G j).property.1 hpjB
          by_cases h2 : (G.BB.adjPairs[j]).2 = r
          · rw [← h2] at hprP
            exact bridgeInt_disjoint_S2 (bridgePathSpec G j).property.1 (bridgePathSpec G j).property.2 hpjB hprP
          · exact G.PQ_disj r j (fun h => hrs (h.trans hjs)) (fun h => h2 h.symm) p ⟨hprP, hpQ⟩
        · have hpQ := bridgeInt_in_Q (bridgePathSpec G i).property.1 hpiB
          by_cases h2 : (G.BB.adjPairs[i]).2 = s
          · rw [← h2] at hpsP
            exact bridgeInt_disjoint_S2 (bridgePathSpec G i).property.1 (bridgePathSpec G i).property.2 hpiB hpsP
          · exact G.PQ_disj s i (fun h => hrs (hir ▸ h.symm)) (fun h => h2 h.symm) p ⟨hpsP, hpQ⟩
        · have hij : i ≠ j := fun h => hrs (by rw [← hir, h, hjs])
          exact G.QQ_disj i j hij p ⟨bridgeInt_in_Q (bridgePathSpec G i).property.1 hpiB,
            bridgeInt_in_Q (bridgePathSpec G j).property.1 hpjB⟩,
      matte_adj := fun r s hrs hadj => by
        have hBridgeWitness : ∀ i : Fin G.BB.adjPairs.length,
            ∃ u v : Fin G.W × Fin G.H,
              matte (G.BB.adjPairs[i]).1 u = true ∧ matte (G.BB.adjPairs[i]).2 v = true ∧ PixelAdj u v := by
          intro i
          let π := (bridgePathSpec G i).val
          have hπ := (bridgePathSpec G i).property.1
          have hlen : 2 ≤ π.length := hπ.1
          have hu_lt : π.length - 2 < π.length := by omega
          have hv_lt : π.length - 1 < π.length := by omega
          let u := π[π.length - 2]
          let v := π[π.length - 1]
          have hv_last : π.getLast? = some v :=
            list_getLast?_eq_getElem_last π (by omega)
          rcases hπ.2.2.2.2 with ⟨wl, hwl, hvS2⟩
          have hvEq : wl = v := Option.some.inj (hwl.symm.trans hv_last)
          have hvMatte : matte (G.BB.adjPairs[i]).2 v = true := hP_sub_matte _ _ (hvEq ▸ hvS2)
          have huMatte : matte (G.BB.adjPairs[i]).1 u = true := by
            by_cases h2 : π.length = 2
            · rcases hπ.2.2.2.1 with ⟨w0, hw0, huS1⟩
              have hhead0 := list_head?_eq_getElem_zero π (by omega)
              have hw0_eq : π[0]'(by omega) = w0 := Option.some.inj (hhead0.symm.trans hw0)
              have huEq : u = w0 := by
                dsimp only [u]; simp only [h2, Nat.sub_self]; exact hw0_eq
              exact hP_sub_matte _ _ (huEq ▸ huS1)
            · exact hbridge_sub_matte i u ((bridgeIntMask_iff π u).mpr
                ⟨π.length - 2, by omega, by omega, List.getElem?_eq_getElem hu_lt⟩)
          have hadj_uv : PixelAdj u v := by
            have hstep : π.length - 2 + 1 = π.length - 1 := by omega
            have hlt_step : π.length - 2 + 1 < (bridgePathSpec G i).val.length := by
              change π.length - 2 + 1 < π.length; omega
            have hle := listAdj_getElem hπ.2.1 (π.length - 2) hlt_step
            simpa [u, v, hstep] using hle
          exact ⟨u, v, huMatte, hvMatte, hadj_uv⟩
        rcases Nat.lt_trichotomy r.val s.val with hlt | heq | hgt
        · have hmem := G.BB.adj_mem r s hlt hadj
          rcases List.getElem_of_mem hmem with ⟨idx, hidx, hEq⟩
          rcases hBridgeWitness ⟨idx, hidx⟩ with ⟨u, v, hu, hv, huv⟩
          have hpair : G.BB.adjPairs[(⟨idx, hidx⟩ : Fin G.BB.adjPairs.length)] = (r, s) := hEq
          rw [hpair] at hu hv
          exact ⟨u, v, hu, hv, huv⟩
        · exact absurd (Fin.ext heq) hrs
        · have hadj' : Spec.Adjacent m (D.reps s) (D.reps r) := by
            rcases hadj with ⟨b, hb, h1, h2⟩; exact ⟨b, hb, h2, h1⟩
          have hmem := G.BB.adj_mem s r hgt hadj'
          rcases List.getElem_of_mem hmem with ⟨idx, hidx, hEq⟩
          rcases hBridgeWitness ⟨idx, hidx⟩ with ⟨u, v, hu, hv, huv⟩
          have hpair : G.BB.adjPairs[(⟨idx, hidx⟩ : Fin G.BB.adjPairs.length)] = (s, r) := hEq
          rw [hpair] at hu hv
          exact ⟨v, u, hv, hu, pixelAdj_symm huv⟩ }

/-! ## 6. Lifting a `Fin k → Fin 4` Representative Coloring Back to `Spec.ColorableWith 4 m` -/

noncomputable def coloringMapOfFin {m : Spec.Map} (D : FinitePixelMap m) (col : Fin D.k → Fin 4) : Spec.Map :=
  fun z1 z2 => ∃ r1 r2 : Fin D.k, m (D.reps r1) z1 ∧ m (D.reps r2) z2 ∧ col r1 = col r2

theorem closure_eq_of_plainMap {m : Spec.Map} (hm : Spec.PlainMap m) {z1 z2 : Spec.Point}
    (hz : m z1 z2) : ∀ b : Spec.Point, Spec.Closure (m z1) b ↔ Spec.Closure (m z2) b := by
  intro b
  have heq : m z1 = m z2 := funext fun w => propext
    ⟨fun h => hm.trans z2 z1 w (hm.symm z1 z2 hz) h, fun h => hm.trans z1 z2 w hz h⟩
  rw [heq]

theorem adjacent_of_rep {m : Spec.Map} (hm : Spec.PlainMap m) {z1 z2 r1 r2 : Spec.Point}
    (hz1 : m r1 z1) (hz2 : m r2 z2) (hadj : Spec.Adjacent m z1 z2) :
    Spec.Adjacent m r1 r2 := by
  rcases hadj with ⟨b, hb, hcl1, hcl2⟩
  exact ⟨b, hb, (closure_eq_of_plainMap hm hz1 b).mpr hcl1, (closure_eq_of_plainMap hm hz2 b).mpr hcl2⟩

theorem colorable4_of_fin_coloring {m : Spec.Map} (hm : Spec.PlainMap m) (D : FinitePixelMap m)
    (col : Fin D.k → Fin 4)
    (hproper : ∀ r s : Fin D.k, r ≠ s → Spec.Adjacent m (D.reps r) (D.reps s) → col r ≠ col s) :
    Spec.ColorableWith 4 m := by
  let kMap := coloringMapOfFin D col
  refine ⟨kMap, { symm := ?_, trans := ?_, sub_domain := ?_, covers := ?_, proper_adj := ?_ }, ?_⟩
  · rintro z1 z2 ⟨r1, r2, h1, h2, hcol⟩
    exact ⟨r2, r1, h2, h1, hcol.symm⟩
  · rintro z1 z2 z3 ⟨r1, r2, h1, h2, hcol12⟩ ⟨r2', r3, h2', h3, hcol23⟩
    have hr2 : r2 = r2' := by
      apply Classical.byContradiction
      intro hne
      exact D.rep_disj r2 r2' hne (hm.trans _ z2 _ h2 (hm.symm _ z2 h2'))
    rw [← hr2] at hcol23
    exact ⟨r1, r3, h1, h3, hcol12.trans hcol23⟩
  · rintro z ⟨r1, _, h1, _, _⟩
    exact hm.trans z (D.reps r1) z (hm.symm _ _ h1) h1
  · intro z w hzw
    have hzin : Spec.inMap m z := hm.trans z w z hzw (hm.symm z w hzw)
    rcases D.rep_surj z hzin with ⟨r, hrz⟩
    exact ⟨r, r, hrz, hm.trans _ z w hrz hzw, rfl⟩
  · rintro z1 z2 ⟨r1, r2, h1, h2, hcol⟩ hadj
    have hreq : r1 = r2 := by
      apply Classical.byContradiction
      intro hne
      exact hproper r1 r2 hne (adjacent_of_rep hm h1 h2 hadj) hcol
    subst hreq
    exact hm.trans z1 (D.reps r1) z2 (hm.symm _ _ h1) h2
  · let dummy : Spec.Point := (Real.ofRat Rat.zero, Real.ofRat Rat.zero)
    let f : Nat → Spec.Point := fun i =>
      if h : i < 4 then
        if hex : ∃ r : Fin D.k, col r = ⟨i, h⟩ then D.reps (Classical.choose hex) else dummy
      else dummy
    refine ⟨f, ?_⟩
    rintro z ⟨r, _, hrz, _, _⟩
    refine ⟨(col r).val, (col r).isLt, ?_⟩
    have hlt4 : (col r).val < 4 := (col r).isLt
    have hex : ∃ r' : Fin D.k, col r' = ⟨(col r).val, hlt4⟩ := ⟨r, Fin.ext rfl⟩
    let r' := Classical.choose hex
    have hr'col : col r' = ⟨(col r).val, hlt4⟩ := Classical.choose_spec hex
    have hfval : f (col r).val = D.reps r' := by
      dsimp only [f]
      rw [dif_pos' hlt4, dif_pos' hex]
    rw [hfval]
    exact ⟨r', r, D.rep_in r', hrz, hr'col⟩

end

end RealPlane
