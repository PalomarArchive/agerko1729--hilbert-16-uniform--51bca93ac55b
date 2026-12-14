module

public import Hilbert16.Flags.Variations.Walk

@[expose] public section

/-! On exponentially short displacements of the argument,
finite Lipschitz constants can be absorbed uniformly. -/

noncomputable section
open Function Filter Set Topology Complex
namespace Hilbert16.Flags.Layout.Profile
open Transfer Complexify Response TrialSegment Spectrum Implicit Deck TargetFamily
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m e : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {i : Fin (n+1)} {side : Bool} {y : ι→ℝ}
local notation "Y" => (ι→ℂ)
local notation "X" => Point n (ι→ℂ)
variable {M A B p : ℝ} {d k r : ℕ} {T : L.TargetFamily m B («Y»:=ι→ℂ)} {φ : β→ℂ→ι→ℂ}
  {P : Profile n ι} {v : ι→ℂ} {R : L.Register bg y} {W : Set α} {a b : β→Point n (ι→ℂ)}
local notation "𝒂" => (P.regained bg T i)
local notation "𝒃" => (P.lowerAt bg T i)
local notation "S" => (T.sweep bg v (T.heightPow k))
local notation "𝒦" => (discs e (T.heightPow k))
local notation "𝒢" => (fun x => P.arc L bg i v (a x))
local notation "Γ" => (fun x => P.swing L bg i v (b x))
attribute [local irreducible] sampleBorder

local notation "𝓦" => (height i ∘ a)
local notation "𝒅" => (discs e (radiusAt i ∘ a))
local notation "𝒆" => (eligible i a e)
local notation "𝒖" => (uncurry 𝒢)
local notation "𝒘" => (uncurry Γ)

variable [l.NeBot] (hc : L.FreezeContext M y bg) {j : Junction n (ι→ℂ)}
local notation "𝒰" => (uncurry (fun x => P.arc L bg i v (j.before x)))
local notation "𝒱" => (uncurry (fun x => P.swing L bg i v (j.after x)))
local notation "ℰ" => (discs j.l (radiusAt i ∘ j.before))

include hc in
theorem Walk.sweep (hs : L.SingleBorder y bg i side (map j.before j.l))
    (hφ : j.phase =ᶠ[j.l] coord i ∘ j.before) (ht : i=0 → Tendsto (Prod.snd ∘ j.after) j.l (𝓝 (lift y)))
    (hw : ∀ᶠ x in j.l,P.Walk L bg i v (j.before x) (j.after x))
    (hp : Tendsto (height i ∘ 𝒰) ℰ atTop → L.SingleBorder y bg i side (map 𝒰 ℰ) → PairsAt R i 𝒰 𝒱 ℰ) :
    P.Sweep R i v j ℰ := by
  obtain ⟨hr,hh⟩ := Walk.border hc hs hw
  have h₀ := (hh.close i le_rfl).norm.eventually_le_const (by simp : ‖(0:ℂ)‖ < 1)
  have he : P.SweepBound L bg i v j ℰ := by
    refine ⟨discs.base,1,?_⟩
    filter_upwards [h₀,discs.base.eventually hφ] with x hx he
    rw [he]
    exact (abs_re_le_norm _).trans hx
  refine ⟨he,?_,?_,hw.mono (fun _ hx => hx.1),hw.mono (fun _ hx => hx.2.1),?_,?_,?_⟩
  · exact PairsAt.edge (j:=P.sweepEdge L bg i v j ℰ he) (hp he.large hr) .rfl
  · refine Reaches.discs (C:=1) ?_
    filter_upwards [hφ] with x hx
    rw [hx,neg_one_mul];exact le_rfl
  · filter_upwards [discs.base.eventually hw,discs.width] with x hw hx
    exact (hw.2.2 _ hx).1
  · intro hi
    filter_upwards [discs.base.eventually hw,discs.width] with x hw hx
    exact (hw.2.2 _ hx).2.1 hi
  intro hi
  have hu : Tendsto (fun x : j.ι × ℂ => x.2) ℰ (𝓝 0) := by
    refine squeeze_zero_norm' discs.width ?_
    have ho := ((sample_overlap hc.analytic hc.symm).pull hs.le).large i le_rfl
    exact (Real.tendsto_exp_neg_atTop_nhds_zero.comp ho).comp discs.base
  simpa only [comp_apply,zero_smul,add_zero] using ((ht hi).comp discs.base).add (hu.smul_const v)

end Hilbert16.Flags.Layout.Profile
