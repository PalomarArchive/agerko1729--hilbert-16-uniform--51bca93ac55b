module

public import Hilbert16.Flags.ZoneJets

@[expose] public section

/-! Testing independent targets on a whole band with
a fixed side constant and arbitrary finite jet order. -/

noncomputable section
open Function Filter Set Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Complexify Transfer Gaussian
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n d : ℕ}
  (L : Layout f l n) {B C A p : ℝ} (y : ι → ℝ) (bg : Fin (n+1) → (ι → ℂ) → ℂ)

structure TargetFamily.BufferedZone {L : Layout f l n} (P : L.TargetFamily m B (Y := ι → ℂ))
    (A : ℝ) (y : ι → ℝ) (bg : Fin (n+1) → (ι → ℂ) → ℂ)
    (Q : β → Gaussian.Request ι d) (C p : ℝ) : Prop where
  jets : P.TargetJets bg Q
  recedes : Gaussian.Request.Receding Q y C m
  order : 2 ≤ p
  zone : ∀ᶠ x in m,P.place x ∈ L.targetZone (P.anchor x) (P.background x) A B p (Fin.last n)
  far : Tendsto P.anchor m l

def zoneFilter (A : ℝ) : Filter (Point n (ι → ℂ)) where
  sets := {s | ∀ {β : Type} {m : Filter β} [m.NeBot] {d : ℕ} {B C p : ℝ}
    (P : L.TargetFamily m B (Y := ι → ℂ)) {Q : β → Gaussian.Request ι d}, P.BufferedZone A y bg Q C p →
      ∀ᶠ x in m,P.point x ∈ s}
  univ_sets  := @fun _ _ _ _ _ _ _ _ _ _ => univ_mem
  sets_of_superset  := @fun _ _ h he _ _ _ _ _ _ _ P _ hP => (h P hP).mono fun _ hx => he hx
  inter_sets  := @fun _ _ h g _ _ _ _ _ _ _ P _ hP => (h P hP).and (g P hP)

lemma zone_ordinary (A : ℝ) : Tendsto Prod.snd (L.zoneFilter y bg A) (𝓝 (lift y)) :=
  @fun _ h _ _ _ _ _ _ _ _ _ hp => (hp.recedes.target_limit.congr' hp.jets.target).eventually h

variable {L y bg} {P : L.TargetFamily m B (Y := ι → ℂ)}
  {Q : β → Gaussian.Request ι d} (h : P.BufferedZone A y bg Q C p)

include h in
lemma TargetFamily.BufferedZone.arrives : Tendsto P.point m (L.zoneFilter y bg A) := by
  rcases m.eq_or_neBot with hm|hm
  · simp [hm]
  exact fun _ hs => hs P h

variable [l.NeBot]
  (hg : ∀ i,L.dep i → AnalyticAt ℂ (bg i) (lift y))
  (hs : ∀ᶠ w in 𝓝 (lift y),∀ i,L.dep i → bg i (conj ∘ w) = conj (bg i w))
include hg hs

include h in
lemma TargetFamily.BufferedZone.testing [m.NeBot] {M : ℝ} (hM : L.Fixed M) (hA : M ≤ A)
    {J : Set (ι → ℂ)} (hj : J ∈ 𝓝 (lift y)) (k : ℕ) :
    ∃ K,∃ T : P.Tested bg J K k A p p,T.line = fun z => (Q z.1).path y 1 0 z.2 := by
  obtain ⟨r,hr,hK⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hj
  obtain ⟨S,hS⟩ := h.jets.attains_line h.recedes hg hs (Metric.closedBall_mem_nhds _ hr)
  obtain ⟨T,hT⟩ := S.tested_fixed hM hA (isCompact_closedBall _ _) hK k ⟨h.order,le_rfl⟩
  exact ⟨_,T,hT.trans hS⟩

theorem LocalSigned.zone_analytic {D : Tree n (ι → ℂ) (n+1)} (h : L.LocalSigned bg (lift y) D) :
    ∀ᶠ A in atTop,∀ᶠ w in L.zoneFilter y bg A,AnalyticAt ℂ D.root w := by
  obtain ⟨M,hM⟩ := L.exists_fixed
  obtain ⟨J,hj,hD⟩ := h
  obtain ⟨k,hk⟩ := hD.tests
  filter_upwards [hk,eventually_ge_atTop M] with A ha hA β m _ d B C p P Q hP
  obtain ⟨_,T,_⟩ := hP.testing hg hs hM hA hj k
  have hh := (ha T.family T.inputs).hol
  rw [T.family.delay_points,add_zero] at hh
  filter_upwards [T.same_point,(T.zone _ hP.zone).eventually hh] with x he hx
  rw [← he];exact hx

end Hilbert16.Flags.Layout
