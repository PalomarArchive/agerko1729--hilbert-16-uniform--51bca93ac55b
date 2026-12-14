module

public import Hilbert16.Flags.CertifiedOperation
public import Hilbert16.Flags.SliceOrder

@[expose] public section

/-! A signed monomial times one analytic coefficient. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Transfer.Tree
open Flags Flags.Layout Generated Exponent
variable {n q : ℕ} {Y : Type}

def atomFn (h : q ≤ n+1) (e : Exponent q) (f : Y → ℂ) (x : Point n Y) :=
  character (fun j (x : Point n Y) => x.1 (down h j)) (.ofAdd e) x * f x.2

def atom : {q : ℕ} → (q ≤ n+1) → Exponent q → (Y → ℂ) → Tree n Y q
  | 0,_,_,f => .tip f
  | _+1,h,e,f => (Index.single (head e)).node (fun _ => atom ((Nat.le_succ _).trans h) (tail e) f)
      (atomFn h e f)

lemma atom_root (h : q ≤ n+1) (e : Exponent q) (f : Y → ℂ) : (atom h e f).root = atomFn h e f := by
  cases q with
  | zero => rw [Subsingleton.elim e 0]; funext x; simp [atomFn,atom,root]
  | succ q => rfl

lemma atom_next (h : q+1 ≤ n+1) (e : Exponent (q+1)) (f : Y → ℂ) (t : ℝ) :
    (atom h e f).next t = if t = head e then atom ((Nat.le_succ _).trans h) (tail e) f else 0 := by
  simp [atom,Index.node,next,Index.next,Index.single]

lemma atom_array (h : q ≤ n+1) (e t : Exponent q) (f : Y → ℂ) :
    (atom h e f).array t.toList = if t = e then f else 0 := by
  induction q with
  | zero => rw [ite_eq_left (Subsingleton.elim _ _)]; rfl
  | succ q ih =>
    rw [toList_succ,array_next,atom_next]
    by_cases ht : head t = head e
    · rw [ite_eq_left ht,ih]
      by_cases hv : tail t = tail e
      · simp [show t = e by rw [← cons_head_tail t,ht,hv,cons_head_tail]]
      · simp [hv,show t ≠ e from fun he => hv (congrArg tail he)]
    simp [ht,show t ≠ e from fun he => ht (congrArg head he)]

lemma atom_sideArray (σ : Bool) (h : q ≤ n+1) (e t : Exponent q) (f : Y → ℂ) :
    (atom h e f).sideArray σ t.toList = if t = e then f else 0 := by
  induction q with
  | zero => rw [ite_eq_left (Subsingleton.elim _ _)]; rfl
  | succ q ih =>
    rw [toList_succ,sideArray_next,atom_next]
    by_cases ht : head t = head e
    · rw [ite_eq_left ht,ih]
      by_cases hv : tail t = tail e
      · simp [show t = e by rw [← cons_head_tail t,ht,hv,cons_head_tail]]
      · simp [hv,show t ≠ e from fun he => hv (congrArg tail he)]
    simp [ht,show t ≠ e from fun he => ht (congrArg head he)]

variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] {J : Set Y} {f : Y → ℂ}

theorem legal_atom (h : q ≤ n+1) (e : Exponent q) (hf : AnalyticOnNhd ℂ f J) :
    (atom h e f).Legal J := by
  induction q with
  | zero => exact fun _ => hf
  | succ q ih => exact Index.node_legal _ _ (fun _ => ih _ _)

theorem formal_atom {R : Type*} [CommRing R] (φ : Read J R) (h : q ≤ n+1) (e : Exponent q)
    (hf : AnalyticOnNhd ℂ f J) : (atom h e f).formal φ = Series.single e (φ.map f) := by
  refine Series.ext fun t => ?_
  rw [formal_coeff φ (legal_atom _ _ hf),atom_array,Series.coeff_single]
  split <;> first | rfl | exact φ.zero

end Hilbert16.Transfer.Tree

namespace Hilbert16.Flags.Layout
open Generated Transfer
variable {α β : Type*} {l : Filter α} {m : Filter β} {f : Frame α} {n q : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {ord : β × ℂ → Y} {g : Y → ℂ}

namespace Moving
variable (T : L.Moving m A B U p drift)

omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] in
lemma atom_eval (h : q ≤ n+1) (e : Exponent q) :
    T.eval ord (Tree.atom h e g).root = character (T.stack h) (.ofAdd e) * (g ∘ ord) := by
  rw [Tree.atom_root]; rfl

theorem fits_atom (T : L.Moving m A B U p) [m.NeBot] (h : q ≤ n+1) (e : Exponent q) (hA : 0 < A)
    (ho : T.OnBand ord K 0) (hg : AnalyticOnNhd ℂ g K) : T.Fits ord (Tree.atom h e g) h := by
  induction q with
  | zero => trivial
  | succ q ih =>
    have hv := ho.higher (Fin.zero_le (top h))
    obtain ⟨C,hC⟩ := ho.compact.exists_bound_of_continuousOn hg.continuousOn
    have hr : T.Regular (top h) 0 (T.zone (top h)) (g ∘ ord) := by
      refine .of_hol ?_ (.bounded (hv.mem.mono fun x hx => hC _ hx))
      filter_upwards [hv.mem,hv.hol] with x hx ha
      exact (hg _ hx).comp_of_eq ha rfl
    have hr' := (T.character_regular h hA e 0).mul hr
    refine T.fits_single (hq := h) (V := Tree.atomFn h e g) ho Subset.rfl
      (Tree.legal_atom _ (Exponent.tail e) hg) (ih _ _) hr' (Exponent.head e) ?_
    rw [T.atom_eval]
    change character (T.stack h) (.ofAdd e) * (g ∘ ord) = _
    rw [split_character _ e,T.first_character,remaining_character,T.stack_tail,mul_assoc]

end Moving

theorem certified_atom (h : q ≤ n+1) (e : Exponent q) (hg : AnalyticOnNhd ℂ g J) :
    L.Certified bg J (Tree.atom h e g) h := by
  refine ⟨Tree.legal_atom _ _ hg,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ)] with A hA
  intro β m _ B U p T ord K hi
  exact T.fits_atom h e hA hi.band (hg.mono hi.subset)

theorem holo_atom (e : Exponent (n+1)) (hg : AnalyticOnNhd ℂ g J) :
    L.HoloAll A bg J (Tree.atom le_rfl e g).root := by
  intro β m _ B U p T ord K hi
  rw [T.atom_eval]
  have hv := hi.band.higher (Fin.zero_le (Fin.last n))
  filter_upwards [hv.mem,hv.hol,T.character_hol le_rfl e 0] with x hx ha hc
  exact hc.mul ((hg _ (hi.subset hx)).comp_of_eq ha rfl)

end Hilbert16.Flags.Layout
