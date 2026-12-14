module

public import Hilbert16.Transfer.Annular.Row

@[expose] public section

/-! Raw estimates for a tree on a family of tests. Their
quantifiers permit the starting point to depend on the cutoff. -/

noncomputable section

namespace Hilbert16.Flags.Layout.Moving

open Set Filter Topology Gluing

variable {α β : Type*} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k h : ℕ} {O P : β → Set ℂ} {G F : β × ℂ → ℂ} {ε δ : ℝ}


open Transfer
variable {q : ℕ} {Y : Type} {ord : β × ℂ → Y} {S : Support}
  {V : Point n Y → ℂ} {H : ℝ → Tree n Y q} {hq : q+1 ≤ n+1}

def point (ord : β × ℂ → Y) (x : β × ℂ) : Point n Y := (fun i => T.Z i x,ord x)

def eval (ord : β × ℂ → Y) (V : Point n Y → ℂ) (x : β × ℂ) := V (T.point ord x)

def partialSum (ord : β × ℂ → Y) (i : Fin (n+1)) (I : Finset ℝ) (H : ℝ → Tree n Y q) :=
  ∑ t ∈ I, Expansion.weight (T.Z i) (-t) * T.eval ord (H t).root

def FitsOn (R : Fin (n+1) → (β × ℂ → ℂ) → Prop) {q : ℕ} (ord : β × ℂ → Y) : Tree n Y q → (q ≤ n+1) → Prop
  | .pair _, _ => True
  | .step V S H, h =>
    R (top h) (T.eval ord V) ∧
    (∀ t, FitsOn R ord (H t) ((Nat.le_succ _).trans h)) ∧
    ∀ d : ℝ, ∀ ε ∈ Ioc (0:ℝ) 1, Expansion.Estimate (T.points 0 (T.collar (top h) ε)) (T.re (top h))
      (T.eval ord V - T.partialSum ord (top h) (S.cut d) H) d

/-- Annular intermediate growth, ordinary growth at full depth. -/
abbrev Fits {q : ℕ} (ord : β × ℂ → Y) := T.FitsOn (q := q) T.RowRegular ord

/-- The whole-zone version for models with no intermediate poles. -/
abbrev WholeFits {q : ℕ} (ord : β × ℂ → Y) := T.FitsOn (q := q) (fun i => T.Regular i 0 (T.zone i)) ord

lemma WholeFits.fits {T : L.Moving m A B U p drift} {V : Tree n Y q} {h : q ≤ n+1}
    (hv : T.WholeFits ord V h) : T.Fits ord V h := by
  induction V with
  | pair => trivial
  | step V S H ih => exact ⟨hv.1.row,fun t => ih t (hv.2.1 t),hv.2.2⟩

@[simp] lemma eval_zero : T.eval ord (0 : Point n Y → ℂ) = 0 := rfl

lemma fits_zero (ord : β × ℂ → Y) (hq : q ≤ n+1) : T.Fits ord (0 : Tree n Y q) hq := by
  induction q with
  | zero => trivial
  | succ q ih =>
    refine ⟨RowRegular.zero,fun _ => ih _,fun d ε _ => ⟨0,?_⟩⟩
    simp [partialSum,Real.exp_nonneg]

def bands (ord : β × ℂ → Y) (J : Set Y) (V : Tree n Y q) : β → TestPath.Bands (J → ℂ) :=
  fun x => V.bands J (fun w => T.point ord (x,w))

lemma rows_raw (V : Tree n Y q) (J : Set Y) (w) :
    raw (T.bands ord J V) w = T.eval ord (V.rows w) := rfl

lemma off_cut (h : ∀ t ∉ S.set, H t = 0) {d : ℝ} {I : Finset ℝ} (hs : S.cut d ⊆ I)
    (hi : ∀ t ∈ I, t ≤ d) : T.partialSum ord i (S.cut d) H = T.partialSum ord i I H := by
  refine Finset.sum_subset hs fun t ht hn => ?_
  have h' : t ∉ S.set := fun h' => hn (Support.mem_cut.mpr ⟨h',hi _ ht⟩)
  simp [h t h']

variable {T}

lemma Fits.row {V : Tree n Y (q+1)} (h : T.Fits ord V hq) :
    T.RowRegular (top hq) (T.eval ord V.root) := by
  cases V
  exact h.1

lemma Fits.regular {V : Tree n Y (n+1)} (h : T.Fits ord V le_rfl) :
    T.Regular (Fin.last n) 0 (T.zone (Fin.last n)) (T.eval ord V.root) :=
  h.row.whole

lemma Fits.rim {V : Tree n Y q} (h : T.Fits ord V ((Nat.le_succ q).trans hq))
    (hi : top hq ≠ 0) : T.PoleRegular (prev (top hq)) 0 (T.rim (top hq)) (T.eval ord V.root) := by
  cases q with
  | zero => exact (hi rfl).elim
  | succ q => exact h.row.pole.restrict (T.rim_annulus _ _)

lemma Fits.extract (h : T.Fits ord (.step V S H) hq) (ho : ∀ t ∉ S.set, H t = 0)
    {d t : ℝ} (ht : t ≤ d) (he : ε ∈ Ioc (0:ℝ) 1) :
    Expansion.Estimate (T.points 0 (T.collar (top hq) ε)) (T.re (top hq))
      (T.eval ord V - T.partialSum ord (top hq) (insert t (S.cut d)) H) d := by
  rw [← T.off_cut ho (Finset.subset_insert _ _) (by
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact ht
    exact (Support.mem_cut.mp hu).2)]
  exact h.2.2 d ε he

end Hilbert16.Flags.Layout.Moving
