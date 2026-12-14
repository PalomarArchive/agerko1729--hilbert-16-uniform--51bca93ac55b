module

public import Hilbert16.Flags.SideIntermediate

@[expose] public section

/-! Fixed-order release on the logarithmic child, with a
threshold independent of the family of moving tests. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.Model
open Transfer
variable {α : Type*} {Y : Type} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] {bg : Fin (n+1) → Y → ℂ} {J : Set Y}
  (P : L.Model bg J) {i : Fin (n+1)}

def cutRow (v N : ℕ) :=
  One.child P.γ (P.charge (Finset.Iic (L.child P.r))) P.action
    (fun k j x => Gevrey.sum (fun a => One.Cutoff.term P.action (P.columns Prod.snd k j) a x) N) v

variable [l.NeBot]
lemma side_row_eq (v N : ℕ) : (∑ a ∈ Finset.range N, (P.coefficient v a).root) =ᶠ[L.sideFilter bg J (L.child P.r)]
    P.cutRow v N := by
  let i := L.child P.r
  refine ⟨0,?_⟩
  filter_upwards [] with A β m _ B U p T ord K hi
  filter_upwards [hi.background.filter_mono ((T.flank_le i 0).trans (T.zone_le (Fin.zero_le i) 0))] with x hx
  have ht := P.coefficient_sum T ord v N hx
  simp only [Finset.sum_apply,Moving.finiteRow,One.child,One.row,Pi.mul_apply,Pi.pow_apply] at ht
  simp only [Finset.sum_apply,cutRow,One.child,One.row,Pi.mul_apply,Pi.pow_apply]
  exact ht

lemma side_release_column (v u N : ℕ) (hu : u ≤ v) :
    Expansion.Estimate (L.sideFilter bg J (L.child P.r)) (height (L.child P.r))
      (P.smoothed v u - fun x => Gevrey.sum (fun a => One.Cutoff.term P.action (P.columns Prod.snd v u) a x) N)
      ((N:ℝ)*(L.coeff P.r (L.child P.r)/2)) := by
  let i := L.child P.r
  let b := L.coeff P.r i/2
  have hp : 0 < b := half_pos (L.coeff_pos P.dep)
  have hr := L.child_lt P.dep
  have ht := (P.E v).fixed P.rate (P.side_size le_rfl hr) ((P.side_shape le_rfl hr).mono fun _ h => h.1)
    (P.side_column_bound v u hu) N
  let C := 2*Gevrey.major (P.E v).C ((P.E v).K/(P.ρ/2)) N
  refine ⟨C,?_⟩
  filter_upwards [ht,L.side_faster bg P.dep le_rfl (P.background P.r).continuousOn hp] with w hw hb
  have he : Real.exp (b*height i w) ≤ P.size w := by
    rw [show L.coeff P.r (L.child P.r)-b = b by dsimp [i,b]; ring] at hb
    exact hb.1
  refine hw.trans ?_
  change C / P.size w ^ N ≤ Real.exp (C - (N:ℝ)*b*height i w)
  rw [Real.exp_sub,mul_assoc,Real.exp_nat_mul]
  exact div_le_div₀ (Real.exp_pos _).le (by linarith [Real.add_one_le_exp C]) (by positivity)
    (pow_le_pow_left₀ (Real.exp_pos _).le he N)

lemma side_power_order (u : ℕ) : ∃ d, Expansion.Estimate
    (L.sideFilter bg J (L.child P.r)) (height (L.child P.r)) (P.action^u) d := by
  induction u with
  | zero => exact ⟨0,0,.of_forall fun w => by simp⟩
  | succ u ih =>
    obtain ⟨d,h⟩ := ih
    rw [pow_succ]
    exact ⟨_,h.mul (P.side_action_order le_rfl (L.child_lt P.dep) (sub_one_lt _))⟩

theorem side_release (v : ℕ) (d : ℝ) : ∀ᶠ N : ℕ in atTop,
    Expansion.Estimate (L.sideFilter bg J (L.child P.r)) (height (L.child P.r))
      (P.row (L.child P.r) v - ∑ a ∈ Finset.range N, (P.coefficient v a).root) d := by
  let i := L.child P.r
  let Q := P.action
  let W := Expansion.weight (P.charge (Finset.Iic i)) (-((v:ℝ)*P.γ))
  let R := fun N u => P.smoothed v u -
    fun x => Gevrey.sum (fun a => One.Cutoff.term Q (P.columns Prod.snd v u) a x) N
  let k := L.sideFilter bg J i
  have hs : Tendsto (fun N : ℕ => (N:ℝ)*(L.coeff P.r i/2)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (half_pos (L.coeff_pos P.dep))
  have he : ∀ᶠ N : ℕ in atTop, ∀ u ∈ Finset.range (v+1), Expansion.Estimate k (height i) (W * Q^u * R N u) d := by
    refine (eventually_all_finset _).mpr fun u hu => ?_
    obtain ⟨s,hh⟩ := P.side_power_order u
    have hg := (P.side_charge_order i v (sub_one_lt _)).mul hh
    filter_upwards [hs.eventually_ge_atTop (d-((v:ℝ)*P.γ*P.c i-1+s))] with N hN
    exact (hg.mul (P.side_release_column v u N (Nat.le_of_lt_succ (Finset.mem_range.mp hu)))).weaken
      ((L.side_large bg J i le_rfl).eventually_ge_atTop 0) (by linarith)
  filter_upwards [he] with N ht
  have h : Expansion.Estimate k (height i) (P.row i v - P.cutRow v N) d := by
    dsimp only [row,cutRow,One.child,One.row]
    rw [← mul_sub,← Finset.sum_sub_distrib,Finset.mul_sum]
    simp_rw [← mul_sub,← mul_assoc]
    exact Expansion.Estimate.sum ht
  exact h.mono ((P.side_row_eq v N).mono fun x hx => by simp only [Pi.sub_apply,hx,i,le_refl])

end Hilbert16.Flags.Layout.Model



