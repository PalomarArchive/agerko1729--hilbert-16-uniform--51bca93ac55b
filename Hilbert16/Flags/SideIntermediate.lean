module

public import Hilbert16.Flags.SideLinear

@[expose] public section

/-! Intermediate signed rows of a single Gevrey transfer. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.Model
open Transfer
variable {α : Type*} {Y : Type} {l : Filter α} {f : Frame α} {n q : ℕ} {L : Layout f l n}
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] {bg : Fin (n+1) → Y → ℂ} {J : Set Y}
  (P : L.Model bg J) {i : Fin (n+1)}

def size (w : Point n Y) := ‖coord P.r w‖
def smoothed := One.smooth P.E P.size P.action (P.columns Prod.snd)

lemma side_column_bound (v u : ℕ) (hu : u ≤ v) :
    (P.E v).Bounds (L.sideFilter bg J i) (P.columns Prod.snd v u) :=
  (L.side_mem bg J i).mono fun _ h k => P.bound _ _ hu k _ h

variable [l.NeBot] (hi : L.child P.r ≤ i) (hr : i < P.r)
include hi hr

lemma side_shape : ∀ᶠ w in L.sideFilter bg J i, P.ρ/2*P.size w ≤ ‖P.action w‖ ∧ ‖P.action w‖ ≤ 2*P.ρ*P.size w := by
  refine ⟨0,?_⟩
  filter_upwards [P.safe] with A h β m _ B U p T ord K hu
  obtain ⟨_,_,_,H,_⟩ := P.passage hu h
  filter_upwards [((H.intermediate hi hr).shape P.rate (H.ordinary hi).bound).filter_mono (T.flank_le _ _)] with x hx
  rw [← P.action_read,T.modulus_eq] at hx
  exact hx

omit [l.NeBot] in
lemma side_size : Tendsto P.size (L.sideFilter bg J i) atTop := by
  intro s hs
  refine ⟨0,?_⟩
  filter_upwards [P.safe] with A h β m _ B U p T ord K hu
  obtain ⟨_,_,_,H,_⟩ := P.passage hu h
  filter_upwards [(((H.intermediate hi hr).large 0).eventually hs).filter_mono (T.flank_le _ _)] with x hx
  rw [T.modulus_eq] at hx
  exact hx

lemma side_action_order {d : ℝ} (hd : d < -L.coeff P.r i) :
    Expansion.Estimate (L.sideFilter bg J i) (height i) P.action d := by
  have hl : 0 < -d-L.coeff P.r i := by linarith
  refine ⟨2*P.ρ,?_⟩
  filter_upwards [P.side_shape hi hr,L.side_faster bg P.dep hi (P.background P.r).continuousOn hl] with w hw he
  rw [show L.coeff P.r i + (-d-L.coeff P.r i) = -d by ring] at he
  rw [sub_eq_add_neg,Real.exp_add,← neg_mul]
  exact hw.2.trans (mul_le_mul (by linarith [Real.add_one_le_exp (2*P.ρ)]) he.2 (norm_nonneg _) (Real.exp_pos _).le)

lemma side_smooth_bound (v u : ℕ) (hu : u ≤ v) :
    ∃ C, ∀ᶠ w in L.sideFilter bg J i, ‖P.smoothed v u w‖ ≤ C := by
  have ht := (P.E v).fixed P.rate (P.side_size hi hr) ((P.side_shape hi hr).mono fun _ h => h.1)
    (P.side_column_bound v u hu) 0
  simp only [Gevrey.sum_zero,sub_zero,pow_zero,div_one] at ht
  exact ⟨_,ht⟩

omit hi in
lemma side_row_order (hi' : L.child P.r < i) (v : ℕ) {d : ℝ} (hd : d < (v:ℝ)*P.γ*P.c i) :
    Expansion.Estimate (L.sideFilter bg J i) (height i) (P.row i v) d := by
  have hz := (L.head_child P.dep).2 i hi'
  have hs : Expansion.Subexponential (L.sideFilter bg J i) (height i) P.action :=
    fun s hs => P.side_action_order hi'.le hr (by rw [hz]; linarith)
  have hv := (L.side_large bg J i le_rfl).eventually_ge_atTop 0
  have hp : Expansion.Subexponential (L.sideFilter bg J i) (height i) (One.row P.action P.smoothed v) := by
    refine fun b hb => Expansion.Estimate.sum fun u hu => ?_
    obtain ⟨C,hC⟩ := P.side_smooth_bound hi'.le hr v u (Nat.le_of_lt_succ (Finset.mem_range.mp hu))
    exact ((hs.pow hv u).mul (.bounded hC hv)) b hb
  obtain ⟨a,ha,ha'⟩ := exists_between hd
  change Expansion.Estimate _ _ (Expansion.weight _ _ * One.row P.action P.smoothed v) _
  rw [mul_comm]
  exact (P.side_charge_order i v ha').mul_subexponential hp ha

omit hi in
theorem side_peel (hi' : L.child P.r < i) (v : ℕ) (D : Tree n Y q) (he : D.root = P.row (prev i) v) :
    L.SideFit bg J ((Index.single ((v:ℝ)*P.γ*P.c i)).node (fun _ => D) (P.row i v)) i := by
  let t := (v:ℝ)*P.γ*P.c i
  refine SideFit.make fun d => ?_
  rw [sideTail_index]
  by_cases h : t ≤ d
  swap
  · have ht : (Index.single t).cut d = ∅ := by ext; simp [Index.mem_cut,Index.single,h]
    rw [ht,Finset.sum_empty,sub_zero]
    exact P.side_row_order hr hi' v (lt_of_not_ge h)
  have ht : (Index.single t).cut d = {()} := by ext u; cases u; simp [Index.mem_cut,Index.single,h]
  rw [ht,Finset.sum_singleton,he]
  refine ⟨0,?_⟩
  refine ⟨0,?_⟩
  filter_upwards [] with A β m _ B U p T ord K hu
  refine .of_forall fun x => ?_
  change ‖(T.eval ord (P.row i v) - Expansion.weight (T.Z i) (-t) * T.eval ord (P.row (prev i) v)) x‖ ≤ _
  rw [P.row_read,P.row_read,T.peel ((Fin.zero_le _).trans_lt hi').ne',sub_self,Pi.zero_apply,norm_zero]
  exact (Real.exp_pos _).le

end Hilbert16.Flags.Layout.Model



