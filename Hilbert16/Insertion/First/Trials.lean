module

public import Hilbert16.Insertion.First.Inverse
public import Hilbert16.Insertion.First.Combined

@[expose] public section

/-! Inverse estimates selected before the trial and activation.
The narrow case only requires alignment of the free part. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre
open Elimination Box Flags Reexpansion
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    {C : X.Centre F A m} {B : Vertex K} {T : B.fields} {L : HitFloor}
    {v : View C.lower {C.C.H} B L T} {s : v.Surface} {t : C.Raised (input_goes v)}
    (r : Trials v s t) {σ τ : ℕ → ℕ} {hσ : StrictMono σ} {N : HitFloor}
    (b : RowSplit s.E)
    (d : K.Differential) (w : K.WidthRules) (a : K.Parameters)
    (hτ : Tendsto τ atTop atTop) (hv : N.Visible (L.r ∘ τ)) (hu : v.Widths)

variable (hb : Core X.box.ranges X.graph.state) {M : ℝ}
include d w hτ hv hb

theorem Trials.control (hg : s.Regular b) (hσ : Tendsto σ atTop atTop)
    (hi : ∀ᶠ i in atTop, (v.address (B.box.atHit (τ i))).1 = X.box.x (σ i))
    (hm : ∀ᶠ i in atTop, |C.site.w (σ i)| ≤ M * N.r i) :
    ∃ k : ℕ, 0 < k ∧ ∀ᶠ n in atTop, ∀ p : ℕ → v.W.Inputs,
      (∀ᶠ i in atTop, ‖p i - input v (τ i)‖ ≤ N.r i ^ k) →
      (∀ᶠ i in atTop, v.W.original (p i) = A.rest.atHit (σ i)) →
      Controls N (fun i => r.jacobian b.keep n (C.raise v.W (p i,A.z (σ i))))
        (fun _ => ContinuousLinearMap.id ℝ _) := by
  obtain ⟨k,hk,he⟩ := r.inverse d w hb N ((input_goes v).comp hτ) (A.z_limit.comp hσ) b.keep s.core M (hg.control hτ hv)
  refine ⟨k,hk,?_⟩
  filter_upwards [he] with n hn p hp he
  apply hn p hp
  · exact (he.and hi).mono fun _ h => (congrArg Prod.fst h.1).trans h.2.symm
  filter_upwards [he,hm] with i he hm
  rw [he,comp_apply,show A.put (A.rest.atHit (σ i),A.z (σ i)) = X.box.atHit (σ i) from Prod.ext rfl (A.read_coords _),
    read_pivot]
  exact hm

theorem Trials.placed_control (hσ : StrictMono σ) (hg : s.Square (D := A.rest) v.W.original)
    (hi : ∀ᶠ i in atTop, v.address (B.box.atHit (τ i)) = A.rest.atHit (σ i))
    (hm : ∀ᶠ i in atTop, |C.site.w (σ i)| ≤ M * N.r i) :
    ∃ k : ℕ, ∀ᶠ n in atTop, ∀ j ≥ k, ∀ P : Placement r hσ τ N n j,
      Controls N (r.jacobian (ContinuousLinearMap.id ℝ _) n ∘ P.position)
        (fun _ => ContinuousLinearMap.id ℝ _) := by
  obtain ⟨k,_,he⟩ := r.control (.all _) d w hτ hv hb (View.Surface.Regular.all s hg)
    hσ.tendsto_atTop (hi.mono fun _ h => congrArg Prod.fst h) hm
  refine ⟨k,?_⟩
  filter_upwards [he] with n hn j hj P
  exact hn P.p ((P.location.and N.valid).mono fun _ h =>
    h.1.trans (pow_le_pow_of_le_one h.2.1.le h.2.2 hj)) P.original

end Hilbert16.Insertion.Vertex.Centre
