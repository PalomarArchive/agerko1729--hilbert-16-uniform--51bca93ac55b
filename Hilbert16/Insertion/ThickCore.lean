module

public import Hilbert16.Insertion.SlotTower
public import Hilbert16.Insertion.CoreCoord

@[expose] public section

/-! Core estimates on freely perturbed inputs, before restricting
to a sheet. This also applies to the width at each earlier slot. -/

noncomputable section
open Function Filter Set Topology
open scoped Classical
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion

theorem Vanishes.iterated {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {l : Filter X} {L : Floor l} {f : X → E}
    {k : ℕ} (h : Vanishes L id k f) : Tendsto (fun z => ‖iteratedFDeriv ℝ k f z‖) l (𝓝 0) := by
  induction k generalizing E with
  | zero => simpa only [norm_iteratedFDeriv_zero,comp_id,norm_zero] using h.small.null.norm
  | succ k ih => simpa only [norm_iteratedFDeriv_fderiv] using ih h.derivative

variable {α β : Type} {D : System α} {E : System β}

theorem System.thick_damped {v : Space D.f → ℝ} (hv : v ∈ D.W.forms)
    (ha : ∀ p, AnalyticAt ℝ v p) (y : Y D.f) (ht : Tendsto v (D.box.drift ×ˢ 𝓝 y) atTop) :
    Core (D.box.drift ×ˢ 𝓝 y) (Real.exp ∘ (-v)) := by
  refine ⟨Eventually.of_forall fun z => (ha z).neg.rexp,fun k => ?_⟩
  have he := D.damped (p := id) (D.thick_ordered y) tendsto_snd hv ht k
  exact ⟨1,he.iterated.eventually (eventually_le_nhds zero_lt_one)⟩

theorem System.thick_weight {a : Exponent (D.n+1)} (ha : 0 ≤ a) (y : Y D.f) :
    Core (D.box.drift ×ˢ 𝓝 y) (D.W.monomial a) := by
  rcases ha.eq_or_lt with h|h
  · rw [← h,D.W.one]; exact Core.const 1
  have hm : D.W.charge a ∈ D.W.forms := D.W.forms.sum_mem fun i _ => D.W.forms.smul_mem _ (D.W.scale_mem i)
  refine D.thick_damped hm ?_ y (D.thickScales.charge_grows h y)
  intro z
  exact Finset.univ.analyticAt_sum fun i _ => ((D.spec i.rev).1 z).const_smul

theorem System.thick_grows {v : Space D.f → ℝ} (hv : v ∈ D.W.forms)
    (ht : Tendsto (v ∘ D.box.atHit) atTop atTop) (y : Y D.f) :
    Tendsto v (D.box.drift ×ˢ 𝓝 y) atTop := by
  rw [D.box.thick_at,tendsto_map'_iff]
  let q := Prod.map D.box.translate (@id (Y D.f))
  let U : D.Vicinity q ((atTop ×ˢ 𝓝 0) ×ˢ 𝓝 y) :=
    ⟨_,tendsto_fst.comp tendsto_fst,y,tendsto_snd,by
      simpa only [q,Prod.map_fst,Box.translate,comp_apply,add_sub_cancel_left] using
        (show Tendsto (fun p : (ℕ × X D.f) × Y D.f => p.1.2) ((atTop ×ˢ 𝓝 0) ×ˢ 𝓝 y) (𝓝 0) from
          tendsto_snd.comp tendsto_fst)⟩
  exact U.grows hv ht

theorem SlotTower.core {S : Slots D E} {U} (h : SlotTower S U) :
    ∀ u ∈ U, ∀ y, Core (E.box.drift ×ˢ 𝓝 y) u := by
  induction h with
  | empty => simp
  | @one α D B G L P =>
    rintro _ rfl y
    have ht := (P.T.grows ((time L).comp P.R.inc.tendsto_atTop) _).comp P.E.box.hits
    exact P.E.thick_damped P.T.log_form (P.T.add.log_spec P.E.M.valid).1 y
      (P.E.thick_grows P.T.log_form ht y)
  | @append α β γ D E F S T U V _ _ ih ik =>
    rintro _ (⟨u,hu,rfl⟩|hu) y
    · have ht := (continuous_fst.tendsto _).comp (T.split.continuous.tendsto y)
      exact Core.pre T.old (ih u hu _) ((T.drifts.comp tendsto_fst).prodMk (ht.comp tendsto_snd))
    exact ik _ hu y

end Hilbert16.Insertion
