module

public import Hilbert16.Flags.JointJump
public import Hilbert16.Flags.JointMotion

@[expose] public section

/-! Decay of the full discrepancy. Negative values of the
height need only the ordinary convergence of the two restored inputs. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {M A B U p : ℝ} {i : Fin (n+1)} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
local notation "Y" => (ι → ℂ)
local notation "X" => Point n (ι → ℂ)
local notation "Ω" => Point n (ι → ℂ) → ℂ
open scoped Classical
namespace Profile
variable {P : Profile n ι} {v : ι→ℂ} {D : Tree n (ι→ℂ) (n+1)}
    {q : ℕ} {u : Point n (ι→ℂ)} {b : ι→ℂ} {s : Point n (ι→ℂ) → (ι→ℂ)}

open Deck TargetFamily
variable {T : L.TargetFamily m B («Y»:=ι→ℂ)} {φ : β → ℂ → ι→ℂ} {d k : ℕ}
local notation "𝒞" => (fun x => request d (φ x) (T.place x) (T.ord x))

variable {r s : ℕ} {e : Filter β}
local notation "𝒂" => proposed bg T
local notation "𝒃" => P.regained bg T i
local notation "𝓕" => Tree.root (D.centralBranch (i.val+1))
local notation "R" => T.heightPow
local notation "Γ" => (uncurry (fun x => P.arc L bg i v (𝒂 x)))

variable {F : (ι→ℂ) →L[ℂ] ℂ}
local notation "θ" => (chosen (P.step v D) bg T F)
local notation "𝒩" => (regained (P.step v D) bg T)
local notation "Λ" => (discs e (R s))
local notation "𝒰" => (fun i x => P.arc L bg i v (𝒂 x))
local notation "𝒟" => (fun (i : Fin (n+1)) => Tree.root (D.centralBranch (i.val+1)))

local notation "𝒯" => (T.sweep bg v (R s))
local notation "V" => (fun x => height i (𝒩 i x))
local notation "j" => (prev i)

theorem Move.base (hi : P.Move bg T v D F y i s e) : Tendsto (fun x => (𝒩 i x).2) e (𝓝 (lift y)) := by
  obtain ⟨_,hh⟩ := hi.at_root.1
  exact hh.base

theorem Move.pair (hi : P.Move bg T v D F y i s e) (hj : P.Move bg T v D F y j s e)
    (hp : P.PivotGap bg 𝒯 D i Λ) (hg : P.Gap bg 𝒯 i Λ) :
    (P.step v D).Gap bg T i e := by
  obtain ⟨t,ht,a,ha⟩ := hi.jump hj hp
  obtain ⟨u,hu,b,hb⟩ := hi.gap hg
  let K := max 0 (max a b)
  have hK : 0 ≤ K := le_max_left ..
  have haK : a ≤ K := (le_max_left a b).trans (le_max_right ..)
  have hbK : b ≤ K := (le_max_right a b).trans (le_max_right ..)
  have ht' := lt_min ht hu
  have hc := (hi.base.sub hj.base).norm.eventually_le_const (by simp : ‖lift y-lift y‖ < (1:ℝ))
  refine ⟨min t u,ht',1+K,?_⟩
  filter_upwards [ha,hb,hc] with x ha hb hc
  change ‖(𝒩 i x).2-(𝒩 j x).2‖ ≤ Real.exp (1+K-min t u*V x)
  by_cases hv : 0 ≤ V x
  · have ht₁ := Real.exp_le_exp.mpr (sub_le_sub haK (mul_le_mul_of_nonneg_right (min_le_left t u) hv))
    have ht₂ := Real.exp_le_exp.mpr (sub_le_sub hbK (mul_le_mul_of_nonneg_right (min_le_right t u) hv))
    have he := dist_triangle (𝒩 i x).2 (𝒰 j x (θ i x)).2 (𝒩 j x).2
    rw [dist_eq_norm,dist_eq_norm,dist_eq_norm] at he
    rw [add_sub_assoc,Real.exp_add]
    have hd := mul_le_mul_of_nonneg_right (Real.add_one_le_exp 1) (Real.exp_pos (K-min t u*V x)).le
    linarith only [he,ha,hb,ht₁,ht₂,hd,norm_nonneg (θ i x - θ j x)]
  · exact hc.trans (Real.one_le_exp_iff.mpr
      (sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos ht'.le (le_of_not_ge hv)).trans (by linarith))))

end Profile
end Hilbert16.Flags.Layout
