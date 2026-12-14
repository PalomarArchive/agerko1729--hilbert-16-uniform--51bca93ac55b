module

public import Hilbert16.Flags.Segment.Fence
public import Hilbert16.Flags.Segment.Universal
public import Hilbert16.Flags.Segment.Compress

@[expose] public section

/-! The buffer threshold in a receding side estimate may be
chosen before the family and its interpolation order. -/

noncomputable section
open Set Filter Function Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.TargetFamily
open Response TrialSegment Implicit Gaussian Complexify Transfer
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {k : Filter γ}
  {f : Frame α} {n d : ℕ} {B A p C : ℝ} {L : Layout f l n}
  {y : ι → ℝ} {Q : β → Gaussian.Request ι d} {i j : Fin (n+1)}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {P : L.TargetFamily m B (Y:=ι → ℂ)}

variable (L B y bg)

def rawFence (i : Fin (n+1)) (p A : ℝ) : Filter (SceneData α ι n) :=
  let P := allScenes L B y bg
  collected L B y bg ⊓ 𝓟 {x | P.place x ∈ L.targetZone (P.anchor x) (P.background x) A B p i ∧
    ∀ j < i,0 ≤ height j (P.point x)} ⊓ comap (P.margin i) (𝓝 0)

lemma allScenes_fence (i : Fin (n+1)) (p A : ℝ) :
    (allScenes L B y bg).fence i p A = rawFence B L y bg i p A ⊓ comap SceneData.anchor l := by
  dsimp only [fence,rawFence]
  ac_rfl

variable {L B y bg}
theorem TargetJets.fence_collect {R : β → Gaussian.Request ι 1} (h : P.TargetJets bg R)
    (ht : Gaussian.Request.Receding R y 2 m) (i : Fin (n+1)) (p A : ℝ) :
    Tendsto (P.capture R) (P.fence i p A) (rawFence B L y bg i p A) := by
  refine le_inf (le_inf ?_ ?_) ?_
  · exact (h.collect ht).mono_left (inf_le_left.trans inf_le_left)
  · exact le_principal_iff.mpr (show ∀ᶠ x in P.fence i p A,
      P.place x ∈ L.targetZone (P.anchor x) (P.background x) A B p i ∧
        ∀ j < i,0 ≤ height j (P.point x) from le_principal_iff.mp (inf_le_left.trans inf_le_right))
  apply map_le_iff_le_comap.mp
  rw [map_map]
  exact (show Tendsto (P.margin i) (P.fence i p A) _ from tendsto_comap.mono_left inf_le_right)

theorem uniform_fences {s : Set (Point n (ι→ℂ))} (he : s ∈ L.sampleBorder y bg i true)
    (B : ℝ) (hp : 2 ≤ p) :
    ∀ᶠ A in atTop, ∃ S ∈ l,∀ {β : Type} {m : Filter β} {d : ℕ} {C : ℝ}
      (P : L.TargetFamily m B (Y:=ι→ℂ)) {Q : β → Gaussian.Request ι d},
      (∀ᶠ x in m,P.anchor x ∈ S) → P.TargetJets bg Q → Gaussian.Request.Receding Q y C m → 2 ≤ d →
        ∀ᶠ x in P.fence i p A,P.point x ∈ s := by
  let U := allScenes L B y bg
  have hr : ∀ᶠ x in U.rim i p,U.point x ∈ s :=
    ((allScenes_jets L B y bg).arrives_border (allScenes_recedes L B y bg) hp i true).eventually he
  filter_upwards [eventually_bind.mp (hr.filter_mono (U.fences i p))] with A hA
  rw [allScenes_fence] at hA
  obtain ⟨V,hV,W,hW,hVW⟩ := mem_inf_iff.mp hA
  obtain ⟨S,hS,hSW⟩ := mem_comap.mp hW
  refine ⟨S,hS,fun {β} {m} {d} {C} P {Q} ha h ht hd => ?_⟩
  obtain ⟨R,hR,hd⟩ := h.cubic ht hd
  have h₀ : P.fence i p A ≤ m := inf_le_left.trans inf_le_left
  filter_upwards [(hR.fence_collect hd i p A).eventually hV,ha.filter_mono h₀] with x hv ha
  have hw : P.capture R x ∈ W := hSW ha
  have hu : P.capture R x ∈ V ∩ W := ⟨hv,hw⟩
  rwa [← hVW] at hu

end Hilbert16.Flags.Layout.TargetFamily




