module

public import Hilbert16.Transfer.Residue.Moment

@[expose] public section

/-! The analytic profiles supply positive charge reserve near
the ordinary center. -/

noncomputable section

namespace Hilbert16.Transfer.Cluster

open Set Filter Topology ODE

variable {c z : ℂ} {a b : Charge} {l k : List Charge}
variable {I : Type*}
open scoped Classical
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {L : Letters I} {J : Set Y}

namespace Input
open Letters
variable [Fintype I] {Q : Set I} {p : Y} {f : Y × (I → ℂ) → ℂ} (H : Input L Q p f) {y : Y} {e : ℝ}

def price (i : I) (x : ℝ × Y) := ‖L.boost (H.g x.2) x.1 i‖*Real.exp (2*L.degree i)

lemma nearby : ∀ᶠ x in 𝓝 ((0:ℝ),p), (∀ i, H.price i x ≤ H.T.span) ∧
    ∀ i ∈ Q, H.price i x ≤ H.rate*H.T.span := by
  have hc (i) : ContinuousAt (H.price i) (0,p) := by
    have hu := (H.hg i).continuousAt
    unfold price
    simp only [norm_boost]
    fun_prop
  have eq (i) : H.price i (0,p) = ‖H.g p i‖*Real.exp (2*L.degree i) := by simp [price,norm_boost]
  apply Filter.Eventually.and
  · exact eventually_all.mpr fun i => ((hc i).eventually_lt continuousAt_const (by rw [eq]; exact H.g₀ i)).mono fun _ h => h.le
  refine (Set.toFinite Q).eventually_all.mpr fun i hi => ?_
  have ha : H.price i (0,p) < H.rate*H.T.span := by
    rw [eq,H.fast i hi,norm_zero,zero_mul]; exact mul_pos H.rpos H.T.span_pos
  exact ((hc i).eventually_lt continuousAt_const ha).mono fun _ h => h.le

lemma fit_boost (hy : H.Good y) (he : 0 < e) (ha : ∀ i, H.price i (e,y) ≤ H.T.span)
    (hb : ∀ i ∈ Q, H.price i (e,y) ≤ H.rate*H.T.span) :
    H.budget.Fits ((L.lift Q).boost (H.terms y) e) := by
  intro w
  have ht := H.T.majorant y hy.mem w.val
  have hv := factors_active (L.boost (H.g y) e) L H.T.span_pos.le H.rpos.le ha hb w
  have hp := H.mpos
  have hr := H.rpos
  have hd : Real.exp (e*(L.lift Q).load w) ≤ Real.exp (e*(w.val.map L.load).sum) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (L.lift_load w) he.le)
  rw [norm_boost,terms,norm_mul,norm_mul]
  calc
    _ ≤ (‖H.D‖*H.M*‖H.T.coeff w.val y‖) * (‖(w.val.map (L.boost (H.g y) e)).prod‖*Real.exp (2*(w.val.map L.degree).sum)) := by
      rw [prod_boost]
      have hk := mul_le_mul_of_nonneg_left hd (show 0 ≤ (‖H.D‖*H.M*‖H.T.coeff w.val y‖) *
        ‖(w.val.map (H.g y)).prod‖*Real.exp (2*(w.val.map L.degree).sum) by positivity)
      convert hk using 1
      · rw [show (L.lift Q).degree w=(w.val.map L.degree).sum from rfl]; ring
      · ring
    _ ≤ (‖H.D‖*H.M*‖H.T.coeff w.val y‖)*(H.rate*H.T.span^w.val.length) := by gcongr
    _ = (H.rate*‖H.D‖*H.M)*(‖H.T.coeff w.val y‖*H.T.span^w.val.length) := by ring
    _ ≤ (H.rate*‖H.D‖*H.M)*H.T.bound w.val := by gcongr
    _ = _ := by unfold budget cost; ring

theorem reach : ∃ (e : ℝ) (V : Set Y) (ho : IsOpen V) (hs : V ⊆ H.domain),
    p ∈ V ∧ (H.family.restrict V ho hs).Reach e := by
  obtain ⟨s,hs,t,ht,h⟩ := mem_nhds_prod_iff.mp H.nearby
  obtain ⟨e,he,he'⟩ := ((show ∀ᶠ e in 𝓝[>] (0:ℝ), e ∈ s from mem_nhdsWithin_of_mem_nhds hs).and self_mem_nhdsWithin).exists
  let V := interior t ∩ H.domain
  refine ⟨e,V,isOpen_interior.inter isOpen_interior,inter_subset_right,⟨mem_interior_iff_mem_nhds.mpr ht,H.mem_domain⟩,he',?_⟩
  intro y hy
  obtain ⟨ha,hb⟩ := h (show (e,y) ∈ s ×ˢ t from ⟨he,interior_subset hy.1⟩)
  exact H.fit_boost (interior_subset hy.2) he' ha hb

end Input
end Hilbert16.Transfer.Cluster

