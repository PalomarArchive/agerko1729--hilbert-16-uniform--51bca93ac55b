module

public import Hilbert16.Transfer.One.Model

@[expose] public section

/-! The infinite family of convergent expressions released
at the child of the leading scale is locally finite in its
head exponent. -/

noncomputable section
namespace Hilbert16.Flags.Layout

open Transfer Generated Set Filter Topology
variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {A B U p : ℝ}

namespace Model
variable [l.NeBot] (P : L.Model bg J)

def actions (v k : ℕ) : Generators ((L.child P.r).val+1) (Fin (v+1)) (Fin (n+1)) where
  step j := exponent (L.child P.r) (L.relative P.r P.c j)
  pos j := L.relative_pos P.dep P.support j
  shift u := L.rowShift P.r P.c P.γ v u k

def coefficient (v k : ℕ) :=
  Tree.generated (L.child P.r).isLt (P.actions v k) fun u => rowFn bg P.a P.g P.r P.c P.γ P.ρ v u k

lemma coefficient_legal (v k) : (P.coefficient v k).Legal J :=
  Tree.generated_legal _ _ fun _ hy u => analytic_rowFn _ _ _ P.rate (P.affine _ hy)
    (fun i => P.background i _ hy) (P.analytic _ _ (Nat.le_of_lt_succ u.isLt) _ _ hy)

lemma coefficient_fits (v k) (h : P.Safe A) : L.FitsAll A bg J (P.coefficient v k) (L.child P.r).isLt := by
  intro β m _ B U p T ord K hi
  exact T.fits_generated _ _ h.1 h.2.2.2 hi.band fun _ hy u =>
    analytic_rowFn _ _ _ P.rate (P.affine _ (hi.subset hy))
      (fun i => P.background i _ (hi.subset hy)) (P.analytic _ _ (Nat.le_of_lt_succ u.isLt) _ _ (hi.subset hy))

lemma locally_finite (v) : Tree.Local (P.coefficient v) := by
  refine ⟨fun d => ?_⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp (L.shifts_large (c := P.c) P.dep P.γ v d)
  refine (finite_Iio N).subset ?_
  rintro k ⟨t,⟨⟨u,w⟩,rfl⟩,ht⟩
  let a := P.actions v k
  have hc : ∀ w : List a.Active, 0 ≤ Exponent.head (a.front.advance w) := by
    intro w
    induction w with
    | nil => exact le_rfl
    | cons j w ih =>
      change 0 ≤ Exponent.head (a.front.step j + a.front.advance w)
      rw [Exponent.head_add]
      exact add_nonneg (a.active_pos j).le ih
  have hle : Exponent.head (L.rowShift P.r P.c P.γ v u k) ≤ a.level (u,w) :=
    le_add_of_nonneg_right (hc w)
  exact lt_of_not_ge fun hk => (hN k hk u.val (Nat.le_of_lt_succ u.isLt)).not_ge (hle.trans ht)

def released (v : ℕ) := (P.locally_finite v).collect (P.row (L.child P.r) v)

lemma released_legal (v) : (P.released v).Legal J :=
  (P.locally_finite v).legal_collect (P.coefficient_legal v)

variable {β : Type} {m : Filter β} (T : L.Moving m A B U p) (ord : β × ℂ → Y)

lemma coefficient_sum (v N) {x : β × ℂ} (he : ∀ j, L.dep j → bg j (ord x) = T.b x.1 j x.2) :
    (∑ k ∈ Finset.range N, T.eval ord (P.coefficient v k).root) x =
      T.finiteRow P.c P.r P.γ P.ρ (P.a ∘ ord) (P.columns ord) v N x := by
  have h := T.read_finite (γ := P.γ) (ρ := P.ρ) (a := P.a) (G := P.a ∘ ord)
    (N := N) (v := v) (d := P.g) (g := P.columns ord) P.dep P.support he rfl (fun _ _ _ _ => rfl)
  rw [← h]
  simp only [Finset.sum_apply,coefficient,T.generated_eval,Moving.read,Generators.read]
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Fin.sum_univ_eq_sum_range]
  rfl

lemma released_fits (v) (h : P.Safe A) : L.FitsAll A bg J (P.released v) (L.child P.r).isLt := by
  intro β m _ B U p T ord K hi
  obtain ⟨M,C,_,H,_⟩ := P.passage hi h
  let r := L.child P.r
  let t := P.locally_finite v
  refine T.fits_collect t (P.coefficient_legal v) (fun k => P.coefficient_fits v k h T hi) ?_ ?_
  · rw [P.row_read]; exact H.row_regular le_rfl (L.child_lt P.dep) v
  intro d ε he
  have ht : ∀ᶠ N : ℕ in atTop, t.index d ⊆ Finset.range N := by
    exact (eventually_all_finset _).mpr fun k _ => (eventually_gt_atTop k).mono fun _ h => Finset.mem_range.mpr h
  obtain ⟨N,hN,D,hd⟩ := (ht.and (H.release v d)).exists
  have hb := T.collar_zone r 0 he
  refine ⟨Finset.range N,hN,D,?_⟩
  rw [P.row_read]
  filter_upwards [hd.filter_mono hb,hi.background.filter_mono (hb.trans (T.zone_le (Fin.zero_le r) 0))]
    with x hx hc
  rw [Pi.sub_apply,P.coefficient_sum T ord v N hc]
  exact hx

end Model
end Hilbert16.Flags.Layout

