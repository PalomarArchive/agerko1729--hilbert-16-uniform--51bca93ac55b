module

public import Hilbert16.Insertion.LiftInputs

@[expose] public section

/-! At a sufficiently large fixed depth, realise the corrected simultaneous
zeros in a new total chart, preserving visibility of every inserted width. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.Vertex.Centre
open Elimination Box Flags
variable {K : GraphRules} {X : Vertex K} {F : X.box.Scalar} {A : X.box.Axis} {m : ℕ}
    (C : X.Centre F A m) {α : Type} {D : System α}

open Reexpansion
variable {C} {B : Vertex K} {T : B.fields} {L : HitFloor}
    {v : View C.lower {C.C.H} B L T} {s : v.Surface} {t : C.Raised (input_goes v)}
    (r : Trials v s t) {σ τ : ℕ → ℕ} (hσ : StrictMono σ) {N : HitFloor}

structure Placement (τ : ℕ → ℕ) (N : HitFloor) (n k : ℕ) where
  p : ℕ → v.W.Inputs
  active : (C.upper v.W).Active v.c σ hσ (fun i => C.raise v.W (p i,A.z (σ i)))
  original : ∀ᶠ i in atTop, v.W.original (p i) = A.rest.atHit (σ i)
  location : ∀ᶠ i in atTop, ‖p i - input v (τ i)‖ ≤ N.r i^k
  exact_zero : ∀ᶠ i in atTop, r.value n (C.raise v.W (p i,A.z (σ i))) = 0
  small : ∃ b : ℝ, ∀ᶠ i in atTop,
    ‖(C.upper v.W).physical (C.raise v.W (p i,A.z (σ i))) - v.W.physical (input v (τ i))‖ ≤ b * N.r i

theorem Trials.place (d : K.Differential) (w : K.WidthRules) (a : K.Parameters) (h : Core X.box.ranges X.graph.state)
    (sq : s.Square (D := A.rest) v.W.original) (hτ : Tendsto τ atTop atTop)
    (orig : ∀ᶠ i in atTop, v.address (B.box.atHit (τ i)) = A.rest.atHit (σ i))
    {M : ℝ} (hv : N.Visible (L.r ∘ τ))
    (hm : ∀ᶠ i in atTop, |C.site.w (σ i)| ≤ M * N.r i) (k : ℕ) :
    ∀ᶠ n in atTop, Nonempty (Placement r hσ τ N n k) := by
  obtain ⟨y,hy,hj⟩ := r.active d w h sq hσ.tendsto_atTop hτ orig hv hm
  filter_upwards [(at_depth atTop).mp hj,(at_depth atTop).mp (hy k),(at_depth atTop).mp (hy 1)] with n hj hk hs
  let p := fun i => y (n,i)
  have hd : ∀ᶠ i in atTop, ‖p i - input v (τ i)‖ ≤ N.r i := by
    apply hs.mono; intro i hi; rw [pow_one] at hi; exact hi
  have he := hj.mono fun _ h => h.1
  have ht := hj.mono fun _ h => h.2.1
  have ha := C.raise_to v.W hσ.tendsto_atTop ((input_goes v).comp hτ) he (squeeze_zero_norm' hd N.zero) ht
  obtain ⟨V⟩ := (C.upper v.W).activate hσ w a ha ht
  exact ⟨p,V,he,hk,hj.mono fun _ h => h.2.2,C.physical_move v.W hσ.tendsto_atTop d w hm orig ht hd⟩

namespace Placement
variable {r hσ} {n k : ℕ} (P : Placement r hσ τ N n k)
  (hτ : Tendsto τ atTop atTop) (hv : N.Visible (L.r ∘ τ))

def position := fun i => C.raise v.W (P.p i,A.z (σ i))
abbrev top := Vertex.of P.active.good
abbrev read := P.active.free.prodCongr P.active.ordinary

include hτ in
theorem ratio {f} (hf : B.system.Roots f) (hu : N.Visible (f ∘ B.graph.push ∘ B.box.atHit ∘ τ)) :
    Tendsto (fun i => f ((C.upper v.W).physical (P.position i)) / f (B.graph.push (B.box.atHit (τ i)))) atTop (𝓝 1) := by
  obtain ⟨b,hb⟩ := P.small
  have he := (B.box.hits.comp hτ).eventually (v.agree.filter_mono B.box.ranges_le_nearby)
  have ht := (v.W.approach v.c).comp ((input_goes v).comp hτ)
  have hh : (f ∘ B.graph.push ∘ B.box.atHit ∘ τ) =ᶠ[atTop] f ∘ v.W.physical ∘ input v ∘ τ :=
    he.mono fun _ h => congrArg f h.symm
  exact (hf.ratio ht hb (hu.congr hh)).congr' (hh.mono fun _ h => congrArg (fun u => _ / u) h.symm)

include hτ hv in
theorem widths (hu : v.Widths) (f) (hf : f ∈ v.W.widths) :
    N.Visible (f ∘ (C.upper v.W).physical ∘ P.position) := by
  have ht : N.Visible (f ∘ B.graph.push ∘ B.box.atHit ∘ τ) := ((hu f hf).visible.pull hτ).transfer hv
  exact ht.of_ratio (P.ratio hτ (v.W.tower.roots f hf) ht) one_ne_zero

end Placement

end Hilbert16.Insertion.Vertex.Centre
