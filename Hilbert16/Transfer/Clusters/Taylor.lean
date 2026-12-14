module

public import Hilbert16.Transfer.Clusters.Profiles

@[expose] public section

/-! Uniform summable letter budgets from the convergent Taylor
expansion of an analytic scalar field. -/

noncomputable section

namespace Hilbert16.Transfer.Cluster

open Set Filter Topology ODE

variable {c z : ℂ} {a b : Charge} {l k : List Charge}
variable {I : Type*}
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] {L : Letters I} {J : Set Y}
open Metric Letters
open Flags.Generated (WordExpansion)

lemma factors (g : I → ℂ) (L : Letters I) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i, ‖g i‖*Real.exp (2*L.degree i) ≤ r) (w : List I) :
    ‖(w.map g).prod‖*Real.exp (2*(w.map L.degree).sum) ≤ r^w.length := by
  induction w with
  | nil => simp
  | cons i w ih =>
    rw [List.map_cons,List.map_cons,List.prod_cons,List.sum_cons,List.length_cons,norm_mul,
      Nat.cast_add,mul_add,Real.exp_add,pow_succ',mul_mul_mul_comm]
    exact mul_le_mul (h i) ih (by positivity) hr

lemma factors_active (g : I → ℂ) (L : Letters I) {r d : ℝ} (hr : 0 ≤ r) (hd : 0 ≤ d)
    {Q : Set I} (h : ∀ i, ‖g i‖*Real.exp (2*L.degree i) ≤ r)
    (he : ∀ i ∈ Q, ‖g i‖*Real.exp (2*L.degree i) ≤ d*r) (w : Active Q) :
    ‖(w.val.map g).prod‖*Real.exp (2*(w.val.map L.degree).sum) ≤ d*r^w.val.length := by
  classical
  obtain ⟨i,hi,hf⟩ := w.2
  have hv := List.perm_cons_erase hi
  rw [(hv.map g).prod_eq,(hv.map L.degree).sum_eq,hv.length_eq,
    List.map_cons,List.map_cons,List.prod_cons,List.sum_cons,List.length_cons,norm_mul,
    Nat.cast_add,mul_add,Real.exp_add,pow_succ',mul_mul_mul_comm,← mul_assoc d]
  exact mul_le_mul (he i hf) (factors g L hr h _) (by positivity) (by positivity)

variable [Fintype I] {Q : Set I} {p : Y} {f : Y × (I → ℂ) → ℂ}
  {a : Y → I → ℂ} {b : Y → ℂ}

structure Input (L : Letters I) (Q : Set I) (p : Y) (f : Y × (I → ℂ) → ℂ) where
  T : WordExpansion p f
  A : ℝ
  M : ℝ
  D : ℂ
  pos : 0 < A
  large : margin A ≤ M
  g : Y → I → ℂ
  u : Y → ℂ
  hu : AnalyticAt ℂ u p
  u₀ : ‖u p‖ < 1
  hg : ∀ i, AnalyticAt ℂ (fun y => g y i) p
  g₀ : ∀ i, ‖g p i‖*Real.exp (2*L.degree i) < T.span
  fast : ∀ i ∈ Q, g p i = 0

namespace Input

variable (H : Input L Q p f) {y : Y}

def cost := ‖H.D‖*H.M
def rate := (1+H.cost*∑' w : Active Q, H.T.bound w.val)⁻¹
def terms (y : Y) (w : Active Q) := H.D * H.T.coeff w.val y * (w.val.map (H.g y)).prod

lemma mpos : 0 < H.M := (margin_pos H.A).trans_le H.large
lemma nonneg : 0 ≤ H.cost := mul_nonneg (norm_nonneg _) H.mpos.le
lemma positive (w : List I) : 0 ≤ H.T.bound w := (mul_nonneg (norm_nonneg _) (pow_nonneg H.T.span_pos.le _)).trans
  (H.T.majorant p (mem_ball_self H.T.radius_pos) w)
lemma spos : 0 ≤ ∑' w : Active Q, H.T.bound w.val := tsum_nonneg fun _ => H.positive _
lemma rpos : 0 < H.rate := inv_pos.mpr (add_pos_of_pos_of_nonneg one_pos (mul_nonneg H.nonneg H.spos))

def budget : (L.lift Q).Budget H.A H.M where
  pos := H.pos
  large := H.large
  weight w := H.rate*H.cost*H.T.bound w.val
  nonneg w := mul_nonneg (mul_nonneg H.rpos.le H.nonneg) (H.positive _)
  sum := (H.T.summable.comp_injective Subtype.val_injective).mul_left _
  small := by
    rw [tsum_mul_left,mul_assoc,rate,← div_eq_inv_mul,div_lt_one
      (add_pos_of_pos_of_nonneg one_pos (mul_nonneg H.nonneg H.spos))]
    linarith

structure Good (y : Y) : Prop where
  mem : y ∈ ball p H.T.radius
  hu : AnalyticAt ℂ H.u y
  small : ‖H.u y‖ ≤ 1
  hg : ∀ i, AnalyticAt ℂ (fun y => H.g y i) y
  amp : ∀ i, ‖H.g y i‖*Real.exp (2*L.degree i) ≤ H.T.span
  fast : ∀ i ∈ Q, ‖H.g y i‖*Real.exp (2*L.degree i) ≤ H.rate*H.T.span

theorem eventually_good : ∀ᶠ y in 𝓝 p, H.Good y := by
  have hi (i) := (H.hg i).continuousAt.norm.mul_const (Real.exp (2*L.degree i))
  have h₁ := eventually_all.mpr fun i => (hi i).eventually_lt continuousAt_const (H.g₀ i)
  have h₂ : ∀ᶠ y in 𝓝 p, ∀ i ∈ Q, ‖H.g y i‖*Real.exp (2*L.degree i) < H.rate*H.T.span := by
    refine (Set.toFinite Q).eventually_all.mpr fun i h => (hi i).eventually_lt continuousAt_const ?_
    rw [H.fast i h,norm_zero,zero_mul]
    exact mul_pos H.rpos H.T.span_pos
  filter_upwards [ball_mem_nhds _ H.T.radius_pos,H.hu.eventually_analyticAt,
    H.hu.continuousAt.norm.eventually_lt continuousAt_const H.u₀,
    eventually_all.mpr (fun i => (H.hg i).eventually_analyticAt),h₁,h₂] with y hy hu hb hg ha he
  exact ⟨hy,hu,hb.le,hg,fun i => (ha i).le,fun i h => (he i h).le⟩

def domain := interior {y | H.Good y}
lemma mem_domain : p ∈ H.domain := mem_interior_iff_mem_nhds.mpr H.eventually_good

end Input
end Hilbert16.Transfer.Cluster

