module

public import Hilbert16.Flags.Intrinsic.MirrorCrossing
public import Hilbert16.Flags.Intrinsic.FolioTests

@[expose] public section

/-! Symmetric registration suffices to choose an equivariant
tree for every convergent real input. -/

noncomputable section
open Function Set Filter Topology
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.Register
open Transfer Complexify
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n q : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
  (C : L.Register bg y) {U : Tree n (ι→ℂ) q}

structure Mirrored : Prop where
  fields : ∀ q F,F ∈ C.panel.fields (q+1) → (star ∘ F ∘ star) ∈ C.panel.fields (q+1)
  edges : ∀ q j,j ∈ C.edge q → ∃ p ∈ C.edge q,j.reflect.Refines p
  strict : ∀ q j,j ∈ C.edge q → j.strict q

variable {C}

theorem Mirrored.checked (h : C.Mirrored) (a b : ℂ) (hu : C.panel.Checked U) :
    C.panel.Checked (U.reflectMix a b) := by
  induction q with
  | zero => exact C.fields_zero
  | succ q ih =>
    refine ⟨?_,fun j hj => ?_,fun t => ?_⟩
    · rw [Tree.reflectMix_root]
      let R := C.panel.fields (q+1)
      exact R.add_mem (R.mul_mem (C.panel.scalar _ a) hu.1)
        (R.mul_mem (C.panel.scalar _ b) (h.fields q _ hu.1))
    · obtain ⟨p,hp,hr⟩ := h.edges q j hj
      exact (hu.2.1 j hj).reflectMix a b (hr.crosses (hu.2.1 p hp)) (h.strict q j hj)
    rw [Tree.reflectMix_next]
    exact ih (hu.2.2 t)

end Hilbert16.Flags.Layout.Register

namespace Hilbert16.Insertion.StateGraph.Folio
open Flags Layout Elimination Transfer Complexify
variable {α ι : Type} [Fintype ι] {B : Box} {D : System α} {G : StateGraph D B}
  (P : G.Folio ι) {q : ℕ} {U : Tree D.n (ι→ℂ) q} {f : B.Scalar}

structure Mirrored : Prop where
  terminal : ∀ᶠ z in 𝓝 (incline B.Y B.b),P.ρ (star z)=star (P.ρ z)
  physical : ∀ᶠ x in B.nearby,star (P.view x)=P.view x
  registers : ∀ᶠ t in P.m,(P.regs t).Mirrored

variable {P}
lemma Mirrored.center (h : P.Mirrored) : star P.center = P.center := by
  have he := h.terminal.self_of_nhds
  have hb : star (incline B.Y B.b) = incline B.Y B.b := by ext i;simp [incline]
  rw [hb] at he
  exact he.symm

theorem Fits.reflectMix (hu : P.Fits U) (hm : P.Mirrored) (a b : ℂ) : P.Fits (U.reflectMix a b) := by
  obtain ⟨O,ho,h⟩ := hu.legal
  have ht : Tendsto star (𝓝 (incline B.Y B.b)) (𝓝 (incline B.Y B.b)) := by
    have hb : star (incline B.Y B.b) = incline B.Y B.b := by ext i;simp [incline]
    simpa only [hb] using continuous_star.tendsto (incline B.Y B.b)
  let J := {z | z ∈ O ∧ star z ∈ O ∧ P.ρ (star z)=star (P.ρ z)}
  have hj : J ∈ 𝓝 (incline B.Y B.b) := inter_mem ho (inter_mem (ht ho) hm.terminal)
  refine ⟨⟨J,hj,h.reflectMix a b (image_mono fun _ hz => hz.1) ?_⟩,?_⟩
  · rintro _ ⟨z,hz,rfl⟩;exact ⟨star z,hz.2.1,hz.2.2⟩
  filter_upwards [hm.registers,hu.checked] with t h hu
  exact h.checked a b hu

variable {V : Tree D.n (ι→ℂ) (D.n+1)}

lemma Mirrored.read (hm : P.Mirrored) (h : V.root ∘ P.view =ᶠ[B.nearby] Complex.ofReal ∘ f) :
    V.pilot.root ∘ P.view =ᶠ[B.nearby] Complex.ofReal ∘ f :=
  (hm.physical.and h).mono fun x hx => V.pilot_read _ (f x) hx.1 hx.2

theorem Tests.pilot (h : P.Tests) (hc : P.Controls) (hm : P.Mirrored) (hf : f ∈ P.algebra.ring) {c : ℝ}
    (ht : Tendsto f B.ranges (𝓝 c)) :
    ∃ U : Tree D.n (ι→ℂ) (D.n+1),P.Fits U ∧ U.Clean ∧ RealLayers U P.y ∧
      (U.root ∘ P.view =ᶠ[B.nearby] Complex.ofReal ∘ f) ∧ U.centerValue P.center = c ∧
      ∀ S ∈ 𝓝 (c:ℂ),∀ᶠ t in P.m,(P.regs t).Inside S U := by
  obtain ⟨V,hv,hd,he,_,_⟩ := h.bounded hc hf ht
  have hu : P.Fits V.pilot := hv.reflectMix hm _ _
  have hr := hm.read he
  obtain ⟨O,ho⟩ := h hu hr
  have he := ho.value ht
  refine ⟨V.pilot,hu,hd.reflectMix _ _,V.pilot_layers _,hr,he,fun S hs => ?_⟩
  rw [← he] at hs
  exact (hc hu ho.radial.near (ho.trim (Box.bounded_of_limit ht)) S hs).mono fun _ hh => hh.2.2

end Hilbert16.Insertion.StateGraph.Folio
