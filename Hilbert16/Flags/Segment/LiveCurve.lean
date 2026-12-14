module

public import Hilbert16.Flags.Segment.UniformCurve
public import Hilbert16.Flags.Segment.CurveSample
public import Hilbert16.Flags.Segment.CurveFirst

@[expose] public section

/-! Gluing estimates for a row on a weak moving master.
The actual point and the master can have different ordinary
inputs. Only the active portion of each row is used. -/

noncomputable section
open Set Filter Function Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.Moving
open TargetFamily Transfer Complexify
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β}
  {f : Frame α} {n d k : ℕ} {M B A p U C : ℝ} {L : Layout f l n}
  {y : ι → ℝ} {Q : β × ℂ → Gaussian.Request ι d} {i : Fin (n+1)}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {drift : Option ℝ} {T : L.Moving m A B U p drift}
  {P X : L.TargetFamily (T.points 0 (T.zone i)) B (Y:=ι→ℂ)}
local notation "ℛ" => T.points 0 (T.zone i)

variable {g : β × ℂ → Point n (ι→ℂ)}

open Response CauchyGreen
variable {F : Point n (ι→ℂ) → ℂ} {S : RowFormula n (ι→ℂ)} {δ : ℝ}
local notation "𝒜" => T.points 0 (T.active i δ)
local notation "γ" => T.independentCurve i g
local notation "x₀" => lowerPoint i ∘ g

variable [l.NeBot] [m.NeBot] (h : T.Restores bg i g) (ht : T.Tracks i g)
    (hm : T.MasterTrial y bg i g) (hc : L.FreezeContext M y bg) (hA : M ≤ A) (hp : 2 ≤ U)
include h ht hm hc hA hp

theorem Restores.activeRow (he : δ ∈ Ioc (0:ℝ) (1/2))
    (hs : samples L i g Prod.snd bg F S 𝒜) : T.ActiveRow i δ (F ∘ g) := by
  have hδ : δ ∈ Ioc (0:ℝ) 1 := ⟨he.1,by linarith [he.2]⟩
  have huv := T.active_zone i δ 0
  obtain ⟨H,hH⟩ := hm.site hc hA hp he
  let R := resetFormula L bg i S
  let D := magnitude (fun x => fderiv ℝ (R.frozen (g x)) ((x₀) x))
  let E := magnitude (fun x => fderiv ℝ (R.live - R.frozen (g x)) ((x₀) x))
  let P := magnitude (fun x => wirtinger (γ x) x.2)
  let Q := magnitude (fun x => fderiv ℝ (γ x) x.2)
  have hr := reset_samples hH hs
  obtain ⟨hb,ho,hd,hf⟩ := h.first ht hH hr
  have hP : T.Costs i 0 (T.active i δ) P := (h.independent_defect hm hc).restrict huv
  have hQ : T.PoleGrowth i 0 (T.active i δ) Q := by
    obtain ⟨C,hC⟩ := h.independent_speed hm hc (by linarith [hc.fixed.large])
    apply Growth.pole
    refine ⟨max 0 C,le_max_left _ _,0,le_rfl,?_⟩
    filter_upwards [hC.filter_mono huv,((T.re_large i 0).eventually_ge_atTop 0).filter_mono huv] with x hh hx
    unfold Q
    rw [norm_magnitude,add_zero]
    exact hh.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right _ _) hx))
  have hK : T.Costs i 0 (T.active i δ) (D*P+Q*E) := (hP.active_mul hδ hd).add (hf.active_mul hδ hQ)
  have hv := (h.independent_smooth hm hc).filter_mono huv
  have hz := h.read_curve hH hs (hv.mono fun _ hh => hh.continuousAt)
  obtain ⟨_,_,_,hq⟩ := hr 1
  have hh : ∀ᶠ x in 𝒜,ContDiffAt ℝ 1 (sectionAt x.1 (F ∘ g)) x.2 ∧
      ‖delta (F ∘ g) x‖ ≤ ‖(D*P+Q*E) x‖ := by
    filter_upwards [hv,hz,hq,h.independent.filter_mono huv] with x hv hz hq hx
    have ha : ContDiffAt ℝ 1 R.live (γ x x.2) := by rw [hx.1];exact hq.smooth
    have ht : DifferentiableAt ℂ (R.frozen (g x)) (γ x x.2) := by rw [hx.1];exact hq.hol.differentiableAt
    refine ⟨(ha.comp _ hv).congr_of_eventuallyEq hz,?_⟩
    rw [delta,Gluing.dbar_congr hz]
    have hd := dbar_read_le (hv.differentiableAt one_ne_zero) (ha.differentiableAt one_ne_zero) ht
    rw [hx.1] at hd
    refine hd.trans_eq ?_
    simp only [Pi.add_apply,Pi.mul_apply,D,E,P,Q,magnitude,comp_apply,← Complex.ofReal_mul,
      ← Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity)]
    ring
  exact ⟨⟨hh.mono fun _ h => h.1,hb,hK.of_le (hh.mono fun _ h => h.2)⟩,ho⟩

theorem Restores.nearRow (hf : L.RowFreezes bg y A i F S) : T.NearRow i (F ∘ g) := by
  filter_upwards [hm.freezes hc hA hp hf,TestPath.small_parameters (by norm_num : 0 < (1:ℝ)/2)]
    with δ hs he using h.activeRow ht hm hc hA hp he hs

end Hilbert16.Flags.Layout.Moving
