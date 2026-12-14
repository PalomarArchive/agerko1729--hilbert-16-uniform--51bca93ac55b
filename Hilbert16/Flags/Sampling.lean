module

public import Hilbert16.Flags.Zone.Swept

@[expose] public section

/-! Stability of a receding independent sample under a
change of target that preserves its real germ. -/

noncomputable section
open Function Set Filter Topology Complex Asymptotics
namespace Hilbert16.Flags.Layout.TargetFamily
open Gaussian Complexify
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {s : Filter γ}
  {f : Frame α} {n d : ℕ} {L : Layout f l n} {B : ℝ}
  {P U : L.TargetFamily m B (Y:=ι→ℂ)} {y : ι→ℝ} {bg : Fin (n+1) → (ι→ℂ) → ℂ}

def Sampling (P : L.TargetFamily m B (Y:=ι→ℂ)) (bg : Fin (n+1) → (ι→ℂ) → ℂ) (y : ι→ℝ) (d : ℕ) : Prop :=
  ∃ Q : β → Gaussian.Request ι d,∃ C,Request.Receding Q y C m ∧ P.TargetJets bg Q

lemma Sampling.reindex (h : P.Sampling bg y d) {r : γ → β} (hr : Tendsto r s m) : (P.reindex hr).Sampling bg y d := by
  obtain ⟨Q,C,hq,ht⟩ := h
  refine ⟨Q ∘ r,C,⟨hq.value.comp hr,hq.jets.comp hr,hq.height.comp hr,hr.eventually hq.accurate⟩,
    ht.pos,hr.eventually ht.place,hr.eventually ht.target,?_⟩
  filter_upwards [hr.eventually ht.reach] with x hx
  exact ⟨hx.target,hx.center,hx.speed⟩

lemma Sampling.retarget [l.NeBot] (h : P.Sampling bg y d) (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y))
    (ha : U.anchor = P.anchor) (hp : U.place = P.place)
    (ht : ∀ᶠ x in m,∀ i,L.dep i → bg i (U.ord x) = U.background x i (U.place x))
    (hz : ∀ᶠ x in m,∀ i,L.dep i → U.background x i ∘ ofReal =ᶠ[𝓝 ((P.place x).re)] P.background x i ∘ ofReal)
    (he : (U.ord-P.ord) =O[m] (fun x => |(P.place x).im|^(d+3))) : U.Sampling bg y d ∧ P.Shift U d := by
  obtain ⟨Q,C,hq,h⟩ := h
  let R := fun x => {Q x with target := U.ord x}
  have hr : ∀ᶠ x in m,U.Reaches bg x (lift (Q x).center) (lift ((Q x).jets 0)) := by
    filter_upwards [h.reach,ht,hz] with x hh ht hz
    refine ⟨ht,fun i hi => ?_,fun i hi => ?_⟩
    · rw [hp];exact (hh.center i hi).trans (hz i hi).eq_of_nhds.symm
    rw [hp];exact (hh.speed i hi).congr_of_eventuallyEq (hz i hi)
  refine ⟨?_,h.compare_shift hq hg ha hp hr d he⟩
  obtain ⟨D,hD⟩ := he.bound
  refine ⟨R,D+C,⟨hq.value,hq.jets,hq.height,?_⟩,h.pos,hp.symm ▸ h.place,.of_forall fun _ => rfl,hr⟩
  filter_upwards [hD,h.target,h.place,hq.accurate] with x hD ht hp ha
  change ‖U.ord x-(Q x).taylor‖ ≤ (D+C)*|(Q x).place.im|^(d+3)
  rw [add_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (Q x).target _).trans (add_le_add ?_ ha)
  simpa only [ht,hp,Pi.sub_apply,norm_pow,Real.norm_eq_abs,abs_abs] using hD

lemma Sampling.attains (h : P.Sampling bg y d) (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y))
    (hs : ∀ᶠ w in 𝓝 (lift y),∀ j,L.dep j → bg j (star ∘ w) = star (bg j w)) :
    Nonempty (P.Attains bg univ) :=
  let ⟨_,_,hr,hq⟩ := h
  hq.attains hr hg hs univ_mem

end Hilbert16.Flags.Layout.TargetFamily

