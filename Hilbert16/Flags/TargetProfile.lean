module

public import Hilbert16.Flags.ProfileJets

@[expose] public section

/-! Estimates on a prescribed independent ordinary
path through a real center and a complex target. -/

noncomputable section
open Function Set Filter Topology Metric
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Transfer DiscEstimate Complexify
variable {α β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ}
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] {bg : Fin (n+1) → Y → ℂ}
  {F : Point n Y → ℂ} {g : Y → ℂ} {y : Y} {P : L.TargetFamily m B (Y := Y)}

def onPath (L : Layout f l n) (bg : Fin (n+1) → Y → ℂ) (F : Point n Y → ℂ)
    (a : α) (φ : ℂ → Y) (z : ℂ) := F (L.jointPoint bg a (z,φ z))

theorem ProfileJets.target [l.NeBot] (h : L.ProfileJets bg y F g) (φ : β → ℂ → Y)
    (ha : ∀ J ∈ 𝓝 y,∃ K ⊆ J,IsCompact K ∧ ∃ S : P.Attains bg K,S.line = uncurry φ)
    (hc : ∀ᶠ x in m,P.place x ∈ L.targetCore (P.anchor x) (P.background x) B (Fin.last n) 1)
    (N : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ x in m,TinyJet (L.onPath bg F (P.anchor x) (φ x)-g ∘ φ x) N ε (P.place x) := by
  rcases m.eq_or_neBot with hm|hm
  · simp [hm]
  obtain ⟨J,hj,s,hs⟩ := h
  obtain ⟨K,hk,hK,S,hS⟩ := ha J hj
  obtain ⟨_,hs,U,hU⟩ := (hs.and (S.tested_line hK hk (s+1) (p := 2) (U := 2) ⟨le_rfl,le_rfl⟩)).exists
  let T := U.family
  let G := fun x : β × ℂ => (L.onPath bg F (P.anchor x.1) (φ x.1)-g ∘ φ x.1) x.2
  have hg : T.eval U.line F - g ∘ U.line =ᶠ[T.points 0 (T.core (Fin.last n) 1)] G := by
    have hv := (T.core_zone (Fin.last n) 0 ⟨one_pos,le_rfl⟩).trans (T.zone_le (Fin.zero_le _) 0)
    filter_upwards [U.inputs.background.filter_mono hv,(T.anchor _ _).eventually U.same] with x hb hu
    have hd : T.point U.line x = L.jointPoint bg (T.a x.1) (x.2,U.line x) :=
      Prod.ext (funext fun i => congrArg Complex.exp (L.jointPath_at hb i).symm) rfl
    change F (T.point U.line x)-g (U.line x) = _
    rw [hd,hu.1,hU,hS];rfl
  have hd := (hs T U.inputs N ε he).filter_mono (T.later (Nat.le_succ s))
  exact (U.core _ ⟨one_pos,le_rfl⟩ hc).eventually (Moving.transfer_jet hg (by omega) hd)

variable {ι : Type} [Fintype ι] {d : ℕ} {C : ℝ} {b : ι → ℝ} {Q : β → Gaussian.Request ι d}
  {bG : Fin (n+1) → (ι → ℂ) → ℂ} {S : L.TargetFamily m B (Y := ι → ℂ)}
  {H : Point n (ι → ℂ) → ℂ} {s : (ι → ℂ) → ℂ}

theorem TargetFamily.TargetJets.profile [l.NeBot] (h : S.TargetJets bG Q)
    (ht : Gaussian.Request.Receding Q b C m)
    (hg : ∀ i,L.dep i → AnalyticAt ℂ (bG i) (lift b))
    (hs : ∀ᶠ w in 𝓝 (lift b),∀ i,L.dep i → bG i (conj ∘ w) = conj (bG i w))
    (hc : ∀ᶠ x in m,S.place x ∈ L.targetCore (S.anchor x) (S.background x) B (Fin.last n) 1)
    (hj : L.ProfileJets bG (lift b) H s) (N : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ x in m,TinyJet (L.onPath bG H (S.anchor x) ((Q x).path b 1 0)-s ∘ (Q x).path b 1 0) N ε (S.place x) := by
  refine hj.target (fun x => (Q x).path b 1 0) ?_ hc N he
  intro J hJ
  obtain ⟨r,hr,hK⟩ := Metric.mem_nhds_iff.mp hJ
  exact ⟨_,(closedBall_subset_ball (half_lt_self hr)).trans hK,isCompact_closedBall _ _,
    h.attains_line ht hg hs (closedBall_mem_nhds _ (half_pos hr))⟩

end Hilbert16.Flags.Layout

namespace Hilbert16.Insertion.StateGraph
open Flags Layout Complexify Elimination Transfer
variable {α : Type} {D : System α} {B : Box} {G : StateGraph D B}
  {bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ} (h : G.Linked bg)
  {F : Point D.n (ComplexSpace B.Y) → ℂ} {f : B.Scalar}
include h

theorem Linked.signed_jets (hs : D.M.TestSigned bg (incline B.Y B.b) F)
    (he : F ∘ G.testAt =ᶠ[B.nearby] Complex.ofReal ∘ f) (hb : B.BoundedValues f) :
    ∃ g,AnalyticAt ℂ g (incline B.Y B.b) ∧ Tendsto F (D.M.interiorFilter bg (incline B.Y B.b)) (𝓝 (g (incline B.Y B.b))) ∧ D.M.ProfileJets bg (incline B.Y B.b) F g := by
  obtain ⟨U,⟨J,hj,hU⟩,hu⟩ := hs.tree
  obtain ⟨r,hr,hj⟩ := Metric.mem_nhds_iff.mp hj
  have hk := ball_mem_nhds (incline B.Y B.b) hr
  have hz := hU.restrict hj
  have hv := h.probe.negative_development hk (convex_ball _ _).isPreconnected hz
    ((hu.comp_tendsto h.probe.interior).trans he) hb
  have ha : (powerFn (0:Exponent (D.n+1)) : Point D.n (ComplexSpace B.Y) → ℂ) = 1 := by simp [powerFn]
  have hd := hz.tree.interior_limit hv hk
  rw [ha,div_one,← Tree.center_array] at hd
  refine ⟨U.centerValue,?_,hd.congr' hu,hz.profile_jets hv hk hu⟩
  rw [Tree.center_array]
  exact hz.legal.analytic_array _ _ (mem_of_mem_nhds hk)

end Hilbert16.Insertion.StateGraph


