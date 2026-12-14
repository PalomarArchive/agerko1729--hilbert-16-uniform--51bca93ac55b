module

public import Hilbert16.Flags.Segment.Overlap
public import Hilbert16.Flags.ResponseTransition

@[expose] public section

/-! Receding samples can be aggregated across all target families.
At a left-finite transition strict slack absorbs constants that
would otherwise depend on the individual family. -/

noncomputable section
open Set Filter Function Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Response TrialSegment Implicit Gaussian Complexify Transfer
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n r : ℕ} {L : Layout f l n}
  {y : ι → ℝ} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {i : Fin (n+1)} {side : Bool}
  {S : Support} {F : Point n (ι→ℂ) → ℂ} {G : ℝ → Point n (ι→ℂ) → ℂ}
  {D : Tree n (ι→ℂ) (r+1)} {J : Set (ι→ℂ)}
local notation "ℬ" => L.sampleBorder y bg i side

def AllEdges (L : Layout f l n) (y : ι → ℝ) (bg : Fin (n+1) → (ι → ℂ) → ℂ)
    (i : Fin (n+1)) (side : Bool) (S : Support) (F : Point n (ι→ℂ) → ℂ) (G : ℝ → Point n (ι→ℂ) → ℂ) :=
  ∀ {β : Type} {m : Filter β} [m.NeBot] {d : ℕ} {B C p : ℝ}
    (P : L.TargetFamily m B (Y:=ι → ℂ)) {Q : β → Gaussian.Request ι d},
    P.TargetJets bg Q → Gaussian.Request.Receding Q y C m → 2 ≤ p →
    Support.Transitions (P.border p i side) (height i ∘ P.point) (F ∘ P.point) S (fun s => G s ∘ P.point)

theorem sample_center : Tendsto Prod.snd ℬ (𝓝 (lift y)) := by
  intro s hs β m _ d B C p P Q h ht hp
  exact ((ht.target_limit.congr' h.target).mono_left (P.border_le ..)).eventually hs

variable [l.NeBot]
  (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ j,L.dep j → bg j (conj ∘ z) = conj (bg j z))
include hg hs

theorem sample_overlap : Overlap L i id ℬ := by
  constructor
  · intro j hj s hu β m _ d B C p P Q h ht hp
    exact ((h.overlap ht hg hs hp i side).large j hj).eventually hu
  · intro j hj
    apply Asymptotics.IsLittleO.of_bound
    intro c hc β m _ d B C p P Q h ht hp
    exact ((h.overlap ht hg hs hp i side).lower j hj).bound hc
  · intro j hj c hc β m _ d B C p P Q h ht hp
    exact (h.overlap ht hg hs hp i side).slow j hj c hc
  intro j s hd hu hl hk c β m _ d B C p P Q h ht hp
  exact (h.overlap ht hg hs hp i side).cost j s hd hu hl hk c

theorem sample_sides (hJ : J ∈ 𝓝 (lift y)) : L.sampleBorder y bg i true ≤ L.sideFilter bg J i := by
  intro s hJ' β m _ d B C p P Q h ht hp
  exact (h.sides ht hg hs hp i hJ).eventually hJ'

theorem AllEdges.aggregate (hE : L.AllEdges y bg i side S F G) :
    Support.Transitions ℬ (height i) F S G := by
  intro t
  obtain ⟨u,hu,he⟩ := S.right_gap t
  refine ⟨0,?_⟩
  intro β m _ d B C p P Q h ht hp
  have hh := hE P h ht hp u
  rw [he] at hh
  have hz := (h.overlap ht hg hs hp i side).large i le_rfl
  filter_upwards [hh.absorb hz hu] with w hw
  simpa only [mem_ofPred_eq,comp_apply,Pi.sub_apply,Finset.sum_apply,zero_sub,neg_mul] using hw

end Hilbert16.Flags.Layout
