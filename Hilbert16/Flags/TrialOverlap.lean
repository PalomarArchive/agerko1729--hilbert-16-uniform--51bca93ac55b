module

public import Hilbert16.Flags.ArcCapture

@[expose] public section

/-! Two trial families with the same first real jet and
nearby target values have comparable angular margins. -/

noncomputable section
open Function Set Filter Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.TargetFamily
open Complexify
variable {α β ι : Type} [Fintype ι] {l : Filter α} [l.NeBot] {m : Filter β} {f : Frame α} {n d : ℕ}
  {L : Layout f l n} {B C : ℝ} {i : Fin (n+1)} {y : ι → ℝ}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ}
  {P U : L.TargetFamily m B (Y := ι → ℂ)} {Q : β → Gaussian.Request ι d}
  (h : P.TargetJets bg Q) (ht : Gaussian.Request.Receding Q y C m)
  (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
  (hs : ∀ᶠ w in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ w) = conj (bg i w))
  (ha : U.anchor = P.anchor) (hp : U.place = P.place)
  (hu : ∀ᶠ x in m,U.Reaches bg x (lift (Q x).center) (lift ((Q x).jets 0)))
include h ha hp hu

theorem TargetJets.same_speed (i : Fin (n+1)) : U.speed i =ᶠ[m] P.speed i := by
  have hb : L.Holo B 0 (fun _ _ => 0) := ⟨fun _ _ _ _ => analyticAt_const,by simp,by simp,by simp⟩
  filter_upwards [h.reach,hu,P.front_strip 0 0 i,P.lower] with x hr hu hf hl
  have hh (j) (hj : L.dep j) := (hu.center _ hj).symm.trans (hr.center _ hj)
  rw [hp] at hh
  have he : L.Matches (U.background x) (P.background x) ((P.place x).re:ℂ) :=
    ⟨hh,hh,fun j hj => ⟨_,by rw [← hp];exact hu.speed _ hj,hr.speed _ hj⟩⟩
  unfold speed
  rw [ha,hp]
  refine he.rate i fun j hj hj' => ?_
  have hk : L.path (P.anchor x) (U.background x) j = L.path (P.anchor x) (fun _ _ => 0) j := funext fun z => L.free_path_independent _ _ _ z hj'
  rw [hk,ofReal_re]
  simpa only [point_zero] using (hf _ hb hl 0 (by simp)).2.2 _ hj

include ht hg hs in
theorem TargetJets.compare (k : ℕ)
    (he : (U.ord-P.ord) =O[m] (fun x => |(P.place x).im|^(k+3)))
    {t ε : ℝ} (ht' : 0 ≤ t) (hε : 0 < ε)
    (hc : ∀ᶠ x in m,P.place x ∈ L.targetCore (P.anchor x) (P.background x) B i (t+ε)) :
    ∀ᶠ x in m,U.place x ∈ L.targetCore (U.anchor x) (U.background x) B i t := by
  obtain ⟨S⟩ := h.attains ht hg hs univ_mem
  have hw := hc.mono fun _ hh => hh.1.2.1
  have hf := S.forward_bounds hw
  have hz := ht.height.congr' (h.place.mono fun _ he => congrArg Complex.im he)
  have hd := hf.height_loss hw hz k
  have hh : Tendsto (U.ord-P.ord) m (𝓝 0) := he.trans_tendsto (by simpa using hz.abs.pow (k+3))
  have hv := ht.target_limit.congr' h.target
  have hj : Tendsto U.ord m (𝓝 (lift y)) := by simpa using hh.add hv
  refine hf.robust ha hp (h.same_speed ha hp hu i) ?_ hd ht' hε hc
  intro j hj'
  obtain ⟨K,J,hJ,hK⟩ := ((hg _ hj').contDiffAt (n := 1)).exists_lipschitzOnWith
  refine IsBigO.trans ?_ he
  refine IsBigO.of_bound K ?_
  filter_upwards [h.reach,hu,hj.eventually hJ,hv.eventually hJ] with x hP hU h₁ h₂
  simpa only [hP.target _ hj',hU.target _ hj',dist_eq_norm,Pi.sub_apply] using hK.dist_le_mul _ h₁ _ h₂

end Hilbert16.Flags.Layout.TargetFamily
