module

public import Hilbert16.Flags.Intrinsic.Extendible
public import Hilbert16.Flags.Intrinsic.AffineJets

@[expose] public section

/-! Analytic substitution and all powers are forced by the affine
inputs and the two elementary graph operations. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Insertion.StateGraph
open Flags Elimination Box.GermRing
variable {α : Type} {D : System α} {B : Box} {G : StateGraph D B}
  {P : Parameter} {H : StateGraph D (P.box B)} {K : (P.box B).Scalar} {u : B.Scalar}

lemma RealPivot.powers (k : G.RealPivot P H K u) (a : Exponent (D.n+1)) :
    H.W.monomial a ∘ P.sectionAt u =ᶠ[B.nearby] G.W.monomial a := by
  rw [G.mono,H.mono]
  filter_upwards [k.state] with x hx
  exact congrArg (D.W.monomial a) (Prod.ext (DFunLike.congr_fun k.free x.1).symm hx.symm)

namespace Recipe
variable (F : Recipe)

theorem solve_extended (k : G.RealPivot P H K u) {R : (P.box B).GermRing}
    (hr : F.valid H R) (hk : K ∈ R.envelope.ring) :
    ∃ S,F.valid G S ∧ ∀ f ∈ R.full,f ∘ P.sectionAt u ∈ S.full := by
  obtain ⟨V,hv,hR,hk⟩ := F.extend hr hk
  let v := Scales.diff K (0,0,1)
  obtain ⟨c,hc,ht⟩ := k.simple
  have hd : v ∈ V.full := partials hk _
  let p : (Unit → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj ()
  obtain ⟨T,hT,hV,hi⟩ := F.tuple (U:=fun x (_:Unit) => v x) (b:=fun _ => c) hv
    (fun _ => hd) (tendsto_pi_nhds.mpr fun _ => ht) ((p.analyticAt _).inv hc)
  have ha : v⁻¹ ∈ T.full := hi
  have he : v⁻¹ * v =ᶠ[(P.box B).nearby] 1 := by
    have hl := Box.tendsto_nearby ht (((Box.GermRing.analytic hd).filter_mono (P.box B).ranges_le_nearby).mono fun _ h => h.continuousAt)
    exact (hl.eventually (eventually_ne_nhds hc)).mono fun _ hh => inv_mul_cancel₀ hh
  obtain ⟨S,hs,hp⟩ := F.solve k hT (hV hk)
  exact ⟨S,hs,fun _ hf => k.pull_full (hV hk) ha he hp (hV (hR hf))⟩

def effective (G : StateGraph D B) (R : B.GermRing) :=
  ∃ S : B.GermRing,F.valid G S ∧ (∀ a,G.W.monomial a ∈ S.full) ∧ R = S.envelope

def protocol : Protocol where
  valid := F.effective
  operates := by
    rintro α D B G _ ⟨S,_,_,rfl⟩
    exact S.envelope_operates
  ordinary := by
    rintro α D B G _ ⟨S,hS,_,rfl⟩ g hg
    exact S.full_envelope (F.read hS hg)
  power := by
    rintro α D B G _ ⟨S,_,hp,rfl⟩ a
    exact S.full_envelope (hp a)
  report := by
    rintro α D B G _ ⟨S,hS,_,rfl⟩ f hf
    obtain ⟨T,hT,_,hf⟩ := F.extend hS (Box.GermRing.mem hf)
    exact F.report hT hf
  initial := by
    intro α D B G ha
    obtain ⟨R,bg,hR,hg,he⟩ := F.initial ha
    refine ⟨R.envelope,bg,⟨R,hR,?_,rfl⟩,hg,fun {_} hf => R.full_envelope (hg.initial_full he hf)⟩
    exact fun a => hg.initial_full he (.ordinary (G.W.regular_monomial a))
  solve := by
    rintro α D B G P H K u _ k ⟨R,hR,hp,rfl⟩ hk
    obtain ⟨S,hS,he⟩ := F.solve_extended k hR (Box.GermRing.mem hk)
    refine ⟨S.envelope,⟨S,hS,?_,rfl⟩,?_⟩
    · exact fun a => Box.GermRing.congr (he _ (hp a)) (k.powers a)
    exact fun _ hf => envelope_pull k.section_near S.envelope_operates (fun _ ht => S.full_envelope (he _ ht)) (Box.GermRing.mem hf)

end Recipe
end Hilbert16.Insertion.StateGraph
