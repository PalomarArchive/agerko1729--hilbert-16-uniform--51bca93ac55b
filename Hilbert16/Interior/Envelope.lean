module

public import Hilbert16.Interior.RootRules

@[expose] public section

/-!
# Real domain control by an envelope of exponential layers

Only a bound by fixed endpoint layers is required.
Slow profiles can be included in the compact tuple,
and the damping can depend on both state and time.
-/

namespace Hilbert16.Interior

open Dulac Filter Set Function
open scoped Topology

noncomputable section

variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {n : ℕ}

structure Envelope (f : KernelArg Q n → ℝ) (K : Set Q) (ρ R : ℝ) (E : Profile n) where
  analytic : AnalyticOnNhd ℝ f (K ×ˢ Metric.closedBall 0 ρ ×ˢ Icc (-R) R)
  radius : 0 < R
  cap : ℝ
  pos : 0 < cap
  small : cap ≤ ρ
  C : ℝ
  nonneg : 0 ≤ C
  gain : cap + C * E.mass (fun _ => cap) < R
  bound : ∀ a ∈ K, ∀ v, ‖v‖ ≤ ρ → ∀ z, |z| ≤ R →
    |f (a,v,z)-f (a,0,z)| ≤ C*‖v‖

namespace Envelope

variable {f : KernelArg Q n → ℝ} {K : Set Q} {ρ R : ℝ} {E : Profile n}

theorem construct (E : Profile n) (hc : IsCompact K) (hρ : 0 < ρ) (hR : 0 < R)
    (hf : AnalyticOnNhd ℝ f (K ×ˢ Metric.closedBall 0 ρ ×ˢ Icc (-R) R)) :
    Nonempty (Envelope f K ρ R E) := by
  let B : Box Q n := ⟨E,false,true,1,zero_lt_one,f⟩
  let M := B.model true
  obtain ⟨C,hC,hb⟩ := M.bound hc (B.model_regular hf true)
  have ht : 0 < 1+C*M.weight := add_pos zero_lt_one (mul_pos hC M.weight_pos)
  let d := min ρ ((R/2)/(1+C*M.weight))
  have hd : 0 < d := lt_min hρ (div_pos (half_pos hR) ht)
  have h₁ : d*(1+C*M.weight) ≤ R/2 := (le_div_iff₀ ht).mp (min_le_right _ _)
  have h₂ : 0 ≤ ∑ i, 1/E.r i := Finset.sum_nonneg fun i _ => (one_div_pos.mpr (E.positive i)).le
  have h₃ : E.mass (fun _ => d) ≤ d*M.weight := by
    change ∑ i, |d|/E.r i ≤ d*(1+1/1+2*∑ i,1/E.r i)
    rw [abs_of_pos hd]
    simp only [div_eq_mul_inv,one_mul,← Finset.mul_sum]
    simp only [one_div] at h₂
    exact mul_le_mul_of_nonneg_left (by linarith) hd.le
  refine ⟨⟨hf,hR,d,hd,min_le_left _ _,C,hC.le,by linarith [mul_le_mul_of_nonneg_left h₃ hC.le],?_⟩⟩
  intro a ha v hv z hz
  exact (hb (a,v,0,z) ⟨ha,mem_closedBall_zero_iff.mpr hv,left_mem_Icc.mpr zero_le_one,
    abs_le.mp hz⟩).2.2

variable (G : Envelope f K ρ R E)

def size (L t : ℝ) := ‖E.val (fun _ => G.cap) L t‖

theorem size_bound {L t : ℝ} (hL : 0 ≤ L) (ht : t ∈ Time) : G.size L t ≤ ρ :=
  ((E.norm_val_le _ hL ht).trans ((pi_norm_le_iff_of_nonneg G.pos.le).mpr
    (fun _ => le_of_eq (abs_of_pos G.pos)))).trans G.small

def Covers (L : ℝ) (F : Plane → ℝ) : Prop :=
  ∀ t ∈ Time, ∀ z, |z| ≤ R → ∃ a ∈ K, ∃ u : Amplitudes n, ‖u‖ ≤ G.size L t ∧
    ∃ μ : ℝ, 0 ≤ μ ∧ |F (t,z)+μ*z| ≤ L*|f (a,u,z)-f (a,0,z)|

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem solve {L : ℝ} (hL : 0 ≤ L) {F : P × Plane → ℝ} {w : P} {v : ℝ}
    (hv : |v| ≤ G.cap) (ha : ∀ u ∈ Strip R, AnalyticAt ℝ F (w,u))
    (hc : G.Covers L (fun u => F (w,u))) :
    (w,v) ∈ valid F ∧ ∀ t ∈ Time, |solution F (w,v) t| < R := by
  let A := (E.cost (fun _ => G.cap) hL).mul G.C G.nonneg
  let B := Cost.const 0 le_rfl
  have hd (t) (ht : t ∈ Time) (z) (hz : |z| ≤ R) :
      ∃ μ : ℝ, 0 ≤ μ ∧ |F (w,t,z)+μ*z| ≤ A.rate t := by
    obtain ⟨a,ha,u,hu,μ,hm,he⟩ := hc t ht z hz
    refine ⟨μ,hm,he.trans ?_⟩
    calc
      _ ≤ L*(G.C*‖u‖) := mul_le_mul_of_nonneg_left (G.bound a ha u (hu.trans (G.size_bound hL ht)) z hz) hL
      _ ≤ L*(G.C*G.size L t) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu G.nonneg) hL
      _ = G.C*(L*G.size L t) := mul_left_comm ..
      _ ≤ A.rate t := mul_le_mul_of_nonneg_left (E.cost_controls _ hL t) G.nonneg
  have hm : Majorizes (fun u => F (w,u)) R A B := by
    intro t ht z hz
    have hp : |z| ≤ R := by simpa [abs_of_nonneg hz.1] using hz.2
    obtain ⟨a,ha',h₁⟩ := hd t ht z hp
    obtain ⟨b,hb',h₂⟩ := hd t ht (-z) (by rwa [abs_neg])
    simp only [B,Cost.const,zero_mul,add_zero]
    constructor <;> linarith [(abs_le.mp h₁).2,(abs_le.mp h₂).1,mul_nonneg ha' hz.1,mul_nonneg hb' hz.1]
  apply controlled G.radius ha hm
  simp only [B,Cost.const,zero_mul,Real.exp_zero,mul_one]
  exact (add_le_add hv (mul_le_mul_of_nonneg_left (E.cost_bound _ hL) G.nonneg)).trans_lt G.gain

end Envelope
end
end Hilbert16.Interior
