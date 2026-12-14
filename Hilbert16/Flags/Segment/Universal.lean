module

public import Hilbert16.Flags.Segment.Border

@[expose] public section

/-! Aggregate independent samples of bounded interpolation
order before choosing the buffer threshold on the side. -/

noncomputable section
open Set Filter Function Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.TargetFamily
open Response TrialSegment Implicit Gaussian Complexify Transfer
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {k : Filter γ}
  {f : Frame α} {n d : ℕ} {L : Layout f l n} {B A p C : ℝ}
  {y : ι → ℝ} {Q : β → Gaussian.Request ι d} {i j : Fin (n+1)}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {P : L.TargetFamily m B (Y:=ι → ℂ)}

structure SceneData (α ι : Type) (n : ℕ) where
  anchor : α
  place : ℂ
  ord : ι → ℂ
  background : Fin (n+1) → ℂ → ℂ
  req : Gaussian.Request ι 1

def capture (P : L.TargetFamily m B (Y:=ι → ℂ)) (R : β → Gaussian.Request ι 1) (x : β) : SceneData α ι n :=
  ⟨P.anchor x,P.place x,P.ord x,P.background x,R x⟩

variable (L B y bg)

def collected : Filter (SceneData α ι n) where
  sets := {s | ∀ {β : Type} {m : Filter β} (P : L.TargetFamily m B (Y:=ι → ℂ)) {R : β → Gaussian.Request ι 1},
    P.TargetJets bg R → Gaussian.Request.Receding R y 2 m → ∀ᶠ x in m,P.capture R x ∈ s}
  univ_sets := @fun _ _ _ _ _ _ => univ_mem
  sets_of_superset := @fun _ _ h he _ _ P _ hP ht => (h P hP ht).mono fun _ hx => he hx
  inter_sets := @fun _ _ h he _ _ P _ hP ht => (h P hP ht).and (he P hP ht)

def allScenes : L.TargetFamily (collected L B y bg ⊓ comap SceneData.anchor l) B (Y:=ι → ℂ) where
  anchor := SceneData.anchor
  far := .inl (tendsto_comap.mono_left inf_le_right)
  place := SceneData.place
  lower := by
    apply Eventually.filter_mono inf_le_left
    intro β m P R h ht
    exact P.lower
  ord := SceneData.ord
  background := SceneData.background

lemma collected_recedes : Gaussian.Request.Receding SceneData.req y 2 (collected L B y bg) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro s hs β m P R h ht;exact ht.value.eventually hs
  · intro s hs β m P R h ht;exact ht.jets.eventually hs
  · intro s hs β m P R h ht;exact ht.height.eventually hs
  intro β m P R h ht;exact ht.accurate

lemma allScenes_recedes : Gaussian.Request.Receding SceneData.req y 2 (collected L B y bg ⊓ comap SceneData.anchor l) :=
  let h := collected_recedes L B y bg
  ⟨h.value.mono_left inf_le_left,h.jets.mono_left inf_le_left,h.height.mono_left inf_le_left,Eventually.filter_mono inf_le_left h.accurate⟩

lemma allScenes_jets : (allScenes L B y bg).TargetJets bg SceneData.req := by
  refine ⟨one_pos,?_,?_,?_⟩
  all_goals apply Eventually.filter_mono inf_le_left
  · intro β m P R h ht;exact h.place
  · intro β m P R h ht;exact h.target
  intro β m P R h ht
  filter_upwards [h.reach] with x hx
  exact ⟨hx.target,hx.center,hx.speed⟩

variable {L B y bg}
theorem TargetJets.collect {R : β → Gaussian.Request ι 1} (h : P.TargetJets bg R)
    (ht : Gaussian.Request.Receding R y 2 m) : Tendsto (P.capture R) m (collected L B y bg) :=
  fun _ hs => hs P h ht

end Hilbert16.Flags.Layout.TargetFamily


