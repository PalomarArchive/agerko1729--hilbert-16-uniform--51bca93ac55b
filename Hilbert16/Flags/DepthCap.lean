module

public import Hilbert16.Flags.DepthPower
public import Hilbert16.Flags.BlendJet
public import Hilbert16.Flags.DiscRates

@[expose] public section

/-! On the junction belt, passing from values and defects to
a finite real jet preserves a positive exponential rate. -/

noncomputable section
open Function Filter Set Topology Complex
namespace Hilbert16.Flags.Layout.TargetFamily
open Transfer
variable {α β Y : Type} {l : Filter α} {m e : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} (P : L.TargetFamily m B (Y:=Y)) (i : Fin (n+1)) (x : β)

variable {P i x} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [l.NeBot] {bg : Fin (n+1) → Y → ℂ}
  {K : Set Y} (S : P.Attains bg K) (hw : ∀ᶠ x in m,|(P.place x).im| * P.speed i x ≤ 2)
include S hw
open DiscEstimate
local notation "v" => (fun x => |Complex.im (P.place x)|)
local notation "D" => P.depthCost i

theorem Attains.depth_cap (k N : ℕ) {s : ℝ} (hs : 0 < s) :
    ∀ᶠ x in m,1/4 ≤ v x*P.speed i x → ∀ F : ℂ → ℂ,
      (∀ w,dist w (P.place x) ≤ v x^k → DiscData N F w (2*Real.exp (-s*D x))) →
      JetCap N F (P.place x) (Real.exp (-(s/2)*D x)) := by
  have hd : ∀ᶠ x in m,∀ j ∈ Finset.Iic N,1/4 ≤ v x*P.speed i x → ∀ F : ℂ → ℂ,
      (∀ w,dist w (P.place x) ≤ v x^k → DiscData N F w (2*Real.exp (-s*D x))) →
      ‖iteratedFDeriv ℝ j F (P.place x)‖ ≤ Real.exp (-(s/2)*D x) := by
    refine (eventually_all_finset _).mpr fun j hj => ?_
    have hj := Finset.mem_Iic.mp hj
    obtain ⟨C,hC,hh⟩ := derivative_radius j
    filter_upwards [S.depth_absorb hw (C*2) (k*j) (half_pos hs),(S.grows i).eventually_ge_atTop 2,hw]
      with x hd hu he hm F hF
    have hp : 0 < v x := pos_of_mul_pos_left ((by norm_num : (0:ℝ)<1/4).trans_le hm) (by linarith)
    have hb : v x ≤ 1 := by nlinarith only [he,mul_le_mul_of_nonneg_left hu hp.le]
    have hq : v x^k ∈ Ioc (0:ℝ) 1 := ⟨pow_pos hp _,pow_le_one₀ hp.le hb⟩
    have hM : ∀ w,dist w (P.place x) ≤ v x^k → DiscData j F w (2*Real.exp (-s*D x)) := by
      intro w hw
      have h := hF _ hw
      exact ⟨h.smooth.of_le (by exact_mod_cast Nat.succ_le_succ hj),h.value,fun t ht => h.defect t (ht.trans hj)⟩
    calc
      _ ≤ C*(2*Real.exp (-s*D x))/(v x^k)^j := hh hq hM
      _ = C*2/(v x^(k*j))*Real.exp (-s*D x) := by rw [pow_mul];ring
      _ ≤ Real.exp (s/2*D x)*Real.exp (-s*D x) := mul_le_mul_of_nonneg_right (hd hm) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add];congr 1;ring
  filter_upwards [hd] with x hd hb F hF
  exact ⟨(hF _ (by rw [dist_self];exact pow_nonneg (abs_nonneg _) _)).smooth.of_le (by exact_mod_cast Nat.le_succ N),
    fun j hj => hd j (Finset.mem_Iic.mpr hj) hb F hF⟩

end Hilbert16.Flags.Layout.TargetFamily


