module

public import Hilbert16.Flags.Variations.GridStroke
public import Hilbert16.Flags.Variations.BroadStep
public import Hilbert16.Flags.Variations.SweepDiscs
public import Hilbert16.Flags.Variations.ReturnedPairs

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

def Walk (P : Profile n ι) (L : Layout f l n) (bg : Fin (n+1) → Y → ℂ) (i : Fin (n+1))
    (v : Y) (a b : X) :=
  P.arc L bg i v a 0 = a ∧ P.swing L bg i v b 0 = b ∧
    ∀ t,‖t‖ ≤ radiusAt i a →
      (∃ r,P.Capture L bg (i.val+1) (shift v (lowerPoint i a) t) r) ∧
      (i≠0 → ∃ r,P.Capture L bg ((prev i).val+1) (shift v (lowerPoint (prev i) b) t) r) ∧
      ‖(P.arc L bg i v a t).2-a.2‖ ≤ Real.exp (-(1/2)*height i a)

lemma Stroke.walk (hs : P.Stroke bg y T i v k a b e)
    (hr : ∀ᶠ x in e,radiusAt i (a x) ≤ T.heightPow k x) (ht : Tendsto 𝓦 e atTop)
    (hh : ∃ C≥(0:ℝ),∀ᶠ x in 𝒦,‖(𝒢 x.1 x.2).2-(a x.1).2‖ ≤ C*‖x.2‖) :
    ∀ᶠ x in e,P.Walk L bg i v (a x) (b x) := by
  obtain ⟨C,hC,hh⟩ := hh
  have hv : ∀ᶠ x in 𝒦,i≠0 → ∃ r,P.Capture L bg ((prev i).val+1) (shift v (lowerPoint (prev i) (b x.1)) x.2) r := by
    by_cases hi : i=0
    · exact .of_forall fun _ h => (h hi).elim
    exact (hs.lower hi).mono fun _ h _ => h
  have hw := (Real.tendsto_exp_atTop.comp (ht.const_mul_atTop (by norm_num : (0:ℝ)<1/2))).eventually_ge_atTop C
  filter_upwards [hs.start,hs.start',hr,hw,discs.every.mp (hs.upper.and (hv.and hh))] with x hu hv hr hw hx
  refine ⟨hu,hv,fun s hs => ?_⟩
  obtain ⟨hu,hv,hh⟩ := hx s (hs.trans hr)
  refine ⟨hu,hv,hh.trans ?_⟩
  calc
    _ ≤ Real.exp (1/2*height i (a x))*radiusAt i (a x) :=
      mul_le_mul hw hs (norm_nonneg _) (Real.exp_nonneg _)
    _ = _ := by rw [radiusAt,← Real.exp_add];congr 1;ring

theorem Walk.border [l.NeBot] (hc : L.FreezeContext M y bg) (hs : L.SingleBorder y bg i side (map a e))
    (hw : ∀ᶠ x in e,P.Walk L bg i v (a x) (b x)) :
    L.SingleBorder y bg i side (map 𝒖 𝒅) ∧ L.Paired bg i (a ∘ Prod.fst) 𝒖 𝒅 := by
  have hh : L.SingleBorder y bg i side (map (a ∘ Prod.fst) 𝒅) := hs.mono (by
    rw [←map_map];exact map_mono discs.base)
  have ht := ((sample_overlap hc.analytic hc.symm).pull hh.le).large i le_rfl
  apply hh.sweep hc (by norm_num : (0:ℝ)<1/2)
  · intro d hd
    filter_upwards [discs.base.eventually hw,discs.width,ht.eventually_ge_atTop 0] with x hx hw ht
    exact (hx.2.2 _ hw).2.2.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hd.le) ht))
  refine .of_forall fun x => ⟨L.rebuild_balanced bg _,fun j hj => ?_⟩
  exact (L.regenerated_free bg hj ((a x.1).1,P.restore L bg (i.val+1) (shift v (lowerPoint i (a x.1)) x.2))).symm

end Hilbert16.Flags.Layout.Profile
