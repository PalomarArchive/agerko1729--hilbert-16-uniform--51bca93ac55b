module

public import Hilbert16.Insertion.First.Ready

@[expose] public section

/-! The pulled ordinary jets approach the original analytic
coefficient germs with the last direction omitted. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre.Image
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    {C : X.Centre F A m} (I : C.Image)
    (d : K.Differential) (w : K.WidthRules) (a : K.Parameters)
    (hb : Core X.box.ranges X.graph.state) (hr : Replays K)
variable {L N : HitFloor} {τ : ℕ → ℕ} {e : Exponent (I.Y.system.n+1)}
    {v : View C.lower {C.C.H} I.Y L ∅} {s : v.Surface} {t : C.Raised (input_goes v)} {r : Trials v s t}
    (hτ : StrictMono τ) {n k : ℕ} {P : Placement r (I.lift.inc.comp hτ) τ N n k}
    {S : P.start.Return} (R : P.Replay S e) (h : P.Ready) (ha : P.Accurate S)
    (hu : ∃ J : HitFloor,J.Visible C.site.mass)
    (hv : v.address =ᶠ[I.Y.box.nearby] I.lift.forward) (hw : I.lift.width = I.Y.chart.W.monomial e)

theorem replay_eq (j : ℕ) : (R.completion h d w a ha).normalized R.weight j =
    (fun z => C.C.coeff (v.W.original (S.rest (R.Q.forward z))) j / S.mu e R.Q.forward z^(m-j)) := by
  funext z
  change C.C.coeff (A.unpack (S.original (R.Q.forward z))).1 j / _ = _
  rw [S.original_rest]


include hu hv hw in
theorem replay_ordinary (j : ℕ) (hj : j ≤ m) :
    ∃ G : I.Y.box.Y → ℝ, JetTest.Ordinary R.Z.box ((R.completion h d w a ha).normalized R.weight j)
      (JetTest.transferred R.Q.originalAxis G) := by
  have ht := (I.Y.box.hits.comp hτ.tendsto_atTop).comp S.index_inc.tendsto_atTop
  have hs := (R.completion h d w a ha).smooth_weight j (S.mu_signed e w R.path) (S.mu_joint e R.path).monomial
  refine I.reference_jets (N := P.budget S) v hv hw R.Q R.matched ht hu _ hj hs ?_
  rw [I.replay_eq d w a hτ R h ha j]
  intro k
  obtain ⟨b,hb,hk⟩ := R.jets j hj k
  exact ⟨b,hb,jets_symm hk⟩

include hu hv hw in
theorem replay_fixed (he : S.Bounded e) (j : ℕ) (hj : j ≤ m) :
    JetTest.Fixed {S.finalAxis he R.Q} ((R.completion h d w a ha).absCoeff j) := by
  obtain ⟨g,hg⟩ := I.replay_ordinary d w a hτ R h ha hu hv hw j hj
  have ht : R.weight = (R.completion h d w a ha).width := S.mu_width e he
  rw [ht] at hg
  exact hg.fixed R.Q.originalAxis (by rintro _ rfl; exact S.final_dir he R.Q)

include hu hv hw in
theorem replay_controlled (j : ℕ) (hj : j ≤ m) :
    JetTest.Controlled R.Z.box ((R.completion h d w a ha).normalized R.weight j) :=
  (I.replay_ordinary d w a hτ R h ha hu hv hw j hj).choose_spec.controlled

end Hilbert16.Insertion.Vertex.Centre.Image

