module

public import Hilbert16.Flags.Zone.Robust

@[expose] public section

/-! Perturbations that keep the first jet on the real ray fixed.
The reverse estimate only uses the reached path of the old family.
This avoids a second interpolation at the perturbed target. -/

noncomputable section
open Function Filter Set Topology Asymptotics
namespace Hilbert16.Flags.Layout.TargetFamily
variable {α β γ Y : Type} {l : Filter α} {m : Filter β} {s : Filter γ} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {i : Fin (n+1)} {d : ℕ}
  (P U : L.TargetFamily m B (Y := Y))

structure Shift (d : ℕ) : Prop where
  anchor : U.anchor = P.anchor
  place : U.place = P.place
  speed : ∀ i,U.speed i =ᶠ[m] P.speed i
  height : Tendsto (fun x => (P.place x).im) m (𝓝 0)
  bound : ∀ j,L.dep j → (fun x => U.background x j (U.place x) - P.background x j (P.place x))
    =O[m] (fun x => |(P.place x).im|^(d+3))

variable {P U}
lemma Shift.reindex (h : P.Shift U d) {π : γ → β} (hπ : Tendsto π s m) :
    (P.reindex hπ).Shift (U.reindex hπ) d :=
  ⟨congrArg (· ∘ π) h.anchor,congrArg (· ∘ π) h.place,fun i => hπ.eventually (h.speed i),
    h.height.comp hπ,fun j hj => (h.bound j hj).comp_tendsto hπ⟩

variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] {bg : Fin (n+1) → Y → ℂ} {K : Set Y}

def Attains.reindex (S : P.Attains bg K) {π : γ → β} (hπ : Tendsto π s m) : (P.reindex hπ).Attains bg K where
  test := S.test ∘ π
  line u := S.line (π u.1,u.2)
  real x := S.real (π x)
  control d := by obtain ⟨M,hM⟩ := S.control d; exact ⟨M,hπ.eventually hM⟩
  margin := by obtain ⟨δ,hδ,hh⟩ := S.margin;exact ⟨δ,hδ,hπ.eventually hh⟩
  matchAt := hπ.eventually S.matchAt

namespace Shift
variable [l.NeBot] (h : P.Shift U d) (S : P.Attains bg K)
include h S

lemma cost {i : Fin (n+1)} (hw : ∀ᶠ x in m,|(P.place x).im| * P.speed i x ≤ 2) :
    Tendsto (fun x => P.speed i x * ‖U.path i x - P.path i x‖) m (𝓝 0) := by
  let δ := fun x => |(P.place x).im|^(d+3)
  have hf := S.forward_bounds hw
  have hd := hf.height_loss hw h.height d
  have hu := (hf.constant (δ := P.speed i * δ) i).trans_tendsto hd
  have hv := hf.difference h.anchor h.place h.bound hu le_rfl
  exact ((isBigO_refl (P.speed i) m).mul hv.norm_left).trans_tendsto hd

lemma reverse_core {t ε : ℝ} (ht : 0 ≤ t) (he : t < ε)
    (hc : ∀ᶠ x in m,U.place x ∈ L.targetCore (U.anchor x) (U.background x) B i ε) :
    ∀ᶠ x in m,P.place x ∈ L.targetCore (P.anchor x) (P.background x) B i t := by
  have hw : ∀ᶠ x in m,|(P.place x).im| * P.speed i x ≤ 2 := by
    filter_upwards [hc,h.speed i] with x hc hs
    rw [← hs,← h.place]
    exact hc.1.2.1
  have hv := (h.cost S hw).eventually_le_const (sub_pos.mpr he)
  filter_upwards [P.lower,hc,h.speed i,hw,hv,((S.forward_bounds hw).grows i).eventually_gt_atTop 0]
    with x hl hc hs hw hv hd
  have he' : t+(ε-t) ≤ P.speed i x * Real.cos (U.path i x).im := by
    rw [← hs,add_sub_cancel]; exact hc.2
  rw [norm_sub_rev] at hv
  obtain ⟨hy,hm⟩ := phase_survives hd ht hc.1.2.2 he' hv
  exact ⟨⟨hl,hw,hy⟩,hm⟩

lemma reverse_if {t ε : ℝ} (ht : 0 ≤ t) (he : t < ε) (i : Fin (n+1)) :
    ∀ᶠ x in m,U.place x ∈ L.targetCore (U.anchor x) (U.background x) B i ε →
      P.place x ∈ L.targetCore (P.anchor x) (P.background x) B i t := by
  let D := {x | U.place x ∈ L.targetCore (U.anchor x) (U.background x) B i ε}
  have hi : Tendsto id (m ⊓ 𝓟 D) m := tendsto_id.mono_left inf_le_left
  refine eventually_inf_principal.mp ((h.reindex hi).reverse_core (S.reindex hi) ht he (i := i) ?_)
  exact eventually_inf_principal.mpr (.of_forall fun _ hx => hx)

variable {A p q e e' : ℝ}

lemma zone (hA : 0 ≤ A) (hp : 2 ≤ p) (hq : p < q) (hd : p ≤ (d:ℝ))
    (hc : ∀ᶠ x in m,P.place x ∈ L.targetZone (P.anchor x) (P.background x) A B p i) :
    ∀ᶠ x in m,U.place x ∈ L.strictZone (U.anchor x) (U.background x) A B q i := by
  have hf := S.zone_bounds hA hp hq hd hc
  exact hf.robust (by linarith) hq h.anchor h.place (h.speed i) h.bound (hf.height_loss h.height)

lemma active (hA : 0 ≤ A) (hp : 2 ≤ p) (hq : p < q) (hd : p ≤ (d:ℝ)) (he : 0 ≤ e) (he' : e < e')
    (hc : ∀ᶠ x in m,P.place x ∈ L.targetActive (P.anchor x) (P.background x) A B p i e) :
    ∀ᶠ x in m,U.place x ∈ L.targetActive (U.anchor x) (U.background x) A B q i e' := by
  have hv := h.zone S hA hp hq hd (hc.mono fun _ hh => hh.1)
  filter_upwards [hv,hc,eventually_all.mpr (h.reverse_if S he he')] with x hv hc hr
  exact ⟨hv.1,fun j hj hh => hc.2 j hj (hr j hh)⟩

end Shift
end Hilbert16.Flags.Layout.TargetFamily
