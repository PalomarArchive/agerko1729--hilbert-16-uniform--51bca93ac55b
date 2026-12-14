module

public import Hilbert16.Flags.ResponseData

@[expose] public section

/-! Sweeping a protected intermediate region enters the
same intermediate region with enlarged margins. -/

noncomputable section
open Function Filter Set Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags
variable {β : Type} {m t : Filter β} {r : β → ℝ}

lemma discs.mono_base (h : t ≤ m) : discs t r ≤ discs m r :=
  inf_le_inf_right _ (comap_mono h)

namespace Layout.TargetFamily
open Complexify Transfer
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n d : ℕ}
  {L : Layout f l n} {B C A p q R δ ε : ℝ} {P : L.TargetFamily m B (Y := ι → ℂ)}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ} {Q : β → Gaussian.Request ι d} {i : Fin (n+1)}

omit [Fintype ι] in
lemma part_le : P.part A p i δ ≤ m := inf_le_left

omit [Fintype ι] in
lemma part_here : ∀ᶠ x in P.part A p i δ,
    P.place x ∈ L.targetActive (P.anchor x) (P.background x) A B p i δ :=
  eventually_inf_principal.mpr (.of_forall fun _ h => h)

omit [Fintype ι] in
lemma part_mono (h : δ ≤ ε) : P.part A p i δ ≤ P.part A p i ε := by
  refine le_inf part_le (le_principal_iff.mpr ?_)
  filter_upwards [part_here] with x hx
  exact ⟨hx.1,fun j hj hm => hx.2 j hj ⟨hm.1,h.trans hm.2⟩⟩

variable [l.NeBot] (h : P.TargetJets bg Q) (ht : Gaussian.Request.Receding Q y C m)
  (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ z) = conj (bg i z))
include h ht hg hs

theorem TargetJets.part_discs (w : ι → ℂ) (hr : ∀ᶠ x in m,r x ≤ R*|(Q x).place.im|^(d+3))
    (hA : 0 ≤ A) (hp : 2 ≤ p) (hq : p < q) (hd : p ≤ (d:ℝ)) (he : 0 ≤ δ) (he' : δ < ε) :
    discs (P.part A p i δ) r ≤ (P.sweep bg w r).part A q i ε := by
  have hv : Tendsto id (P.part A p i δ) m := tendsto_id.mono_left part_le
  let X := P.reindex hv
  have hX : X.TargetJets bg Q := ⟨h.pos,hv.eventually h.place,hv.eventually h.target,
    (hv.eventually h.reach).mono fun _ ⟨a,b,c⟩ => ⟨a,b,c⟩⟩
  have ht' : Gaussian.Request.Receding Q y C (P.part A p i δ) :=
    ⟨ht.value.comp hv,ht.jets.comp hv,ht.height.comp hv,hv.eventually ht.accurate⟩
  exact le_inf (discs.mono_base part_le) (le_principal_iff.mpr
    (hX.sweep_active ht' hg hs w (hr.filter_mono part_le) hA hp hq hd he he' (part_here (P := P))))

end Layout.TargetFamily
end Hilbert16.Flags


