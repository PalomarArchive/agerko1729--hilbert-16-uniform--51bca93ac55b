module

public import Hilbert16.Interior.BridgeCode

@[expose] public section

/-! # Linking two released graphs by polynomial equations -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Interior.Bridge
variable {X Y Z : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  {T : Set Atom} {U : Set X} {W : Set Y} {f : X → Y} {g : Y → Z}

namespace Lift
variable (L : Lift T U f) (M : Lift T W g)

include L M in
theorem compose (ho : IsOpen U) (hw : IsOpen W) : Code T (U ∩ f ⁻¹' W) (g ∘ f) := by
  obtain ⟨d,hd,hder⟩ := L.derivative ho
  have hv : IsOpen (U ∩ f ⁻¹' W) := isOpen_iff_mem_nhds.mpr fun x hx =>
    inter_mem (ho.mem_nhds hx.1) ((hder x hx.1).continuousAt.preimage_mem_nhds (hw.mem_nhds hx.2))
  let i := ContinuousLinearMap.fst ℝ L.V.X M.V.X
  let j := ContinuousLinearMap.snd ℝ L.V.X M.V.X
  let q := L.q.comp i
  let r := M.q.comp j
  let a := L.a.prod M.a
  let k := q.prod r
  have h₁ : Poly a k (fun x => L.r (i x)) := (L.poly_r.pull i).left r
  have h₂ : Poly a k (fun x => M.r (j x)) := (M.poly_r.pull j).right q
  have h₃ : Poly a k (fun x => M.back (j x)-L.F (i x)) :=
    (Poly.linear (M.back.comp j) .var).sub ((L.poly_F.pull i).left r)
  have ha : Poly a k (fun x => L.d (i x)) := (L.poly_d.pull i).left r
  have hb : Poly a k (fun x => M.d (j x)) := (M.poly_d.pull j).right q
  have hc : Poly a k (fun x => d (i x)) := (hd.pull i).left r
  let up := fun x => (L.up x,M.up (f x))
  refine ⟨_,hv,Subset.rfl,⟨⟨a,L.permit.prod M.permit,space (L.V.X × M.V.X),space (L.R.X × M.R.X × Y),
    k,L.back.comp i,up,fun _ hx => ⟨L.inside hx.1,M.inside hx.2⟩,fun _ hx => L.section' _ hx.1,
    _,ha.clmProd (hb.clmComp hc),fun x hx => (L.deriv _ hx.1).prodMk ((M.deriv _ hx.2).comp _ (hder _ hx.1)),
    _,h₁.pair (h₂.pair h₃),?_,?_,_,(M.poly_F.pull j).right q,fun _ hx => M.output _ hx.2⟩⟩⟩
  · intro x hx
    exact Prod.ext (L.zero _ hx.1) (Prod.ext (M.zero _ hx.2)
      (sub_eq_zero.mpr ((M.section' _ hx.2).trans (L.output _ hx.1).symm)))
  intro x hx
  have hu : ∀ᶠ w in 𝓝 (up x), L.back (i w) ∈ U := ((L.back.comp i).continuous.continuousAt.eventually
    (ho.mem_nhds (show L.back (L.up x) ∈ U by rw [L.section' _ hx.1]; exact hx.1)))
  filter_upwards [i.continuous.continuousAt.eventually (L.unique x hx.1),j.continuous.continuousAt.eventually (M.unique _ hx.2),hu]
    with w hL hM hu he
  have h₁ := hL (congrArg Prod.fst he)
  have h₂ := hM (congrArg (fun x => x.2.1) he)
  have h₃ : M.back (j w) = L.F (i w) := sub_eq_zero.mp (congrArg (fun x => x.2.2) he)
  rw [h₁,L.output _ hu] at h₃
  exact Prod.ext h₁ (h₂.trans (congrArg M.up h₃))

include L in
theorem parallel {g : X → Z} (M : Lift T U g) (ho : IsOpen U) : Code T U (fun x => (f x,g x)) := by
  let i := ContinuousLinearMap.fst ℝ L.V.X M.V.X
  let j := ContinuousLinearMap.snd ℝ L.V.X M.V.X
  let q := L.q.comp i
  let r := M.q.comp j
  let a := L.a.prod M.a
  let k := q.prod r
  have h₁ : Poly a k (fun x => L.r (i x)) := (L.poly_r.pull i).left r
  have h₂ : Poly a k (fun x => M.r (j x)) := (M.poly_r.pull j).right q
  have h₃ : Poly a k (fun x => M.back (j x)-L.back (i x)) :=
    (Poly.linear (M.back.comp j) .var).sub (Poly.linear (L.back.comp i) .var)
  have ha : Poly a k (fun x => L.d (i x)) := (L.poly_d.pull i).left r
  have hb : Poly a k (fun x => M.d (j x)) := (M.poly_d.pull j).right q
  have hf : Poly a k (fun x => L.F (i x)) := (L.poly_F.pull i).left r
  have hg : Poly a k (fun x => M.F (j x)) := (M.poly_F.pull j).right q
  let up := fun x => (L.up x,M.up x)
  refine ⟨_,ho,Subset.rfl,⟨⟨a,L.permit.prod M.permit,space (L.V.X × M.V.X),space (L.R.X × M.R.X × X),
    k,L.back.comp i,up,fun _ hx => ⟨L.inside hx,M.inside hx⟩,fun _ hx => L.section' _ hx,
    _,ha.clmProd hb,fun x hx => (L.deriv x hx).prodMk (M.deriv x hx),
    _,h₁.pair (h₂.pair h₃),?_,?_,_,hf.pair hg,fun _ hx => Prod.ext (L.output _ hx) (M.output _ hx)⟩⟩⟩
  · intro x hx
    exact Prod.ext (L.zero _ hx) (Prod.ext (M.zero _ hx) (sub_eq_zero.mpr ((M.section' _ hx).trans (L.section' _ hx).symm)))
  intro x hx
  filter_upwards [i.continuous.continuousAt.eventually (L.unique x hx),j.continuous.continuousAt.eventually (M.unique x hx)] with w hL hM he
  have h₁ := hL (congrArg Prod.fst he)
  have h₂ := hM (congrArg (fun x => x.2.1) he)
  have h₃ : M.back (j w) = L.back (i w) := sub_eq_zero.mp (congrArg (fun x => x.2.2) he)
  exact Prod.ext h₁ (h₂.trans (congrArg M.up h₃))

end Lift

namespace Code

theorem comp (hg : Code T W g) (hf : Code T U f) (hm : MapsTo f U W) : Code T U (fun x => g (f x)) := by
  obtain ⟨V,ho,hv,⟨L⟩⟩ := hf
  obtain ⟨D,hw,hd,⟨M⟩⟩ := hg
  exact (L.compose M ho hw).mono fun _ hx => ⟨hv hx,hd (hm hx)⟩

theorem map (hf : Code T U f) (hg : Code T univ g) : Code T U (fun x => g (f x)) :=
  hg.comp hf (fun _ _ => mem_univ _)

theorem pair {g : X → Z} (hf : Code T U f) (hg : Code T U g) : Code T U (fun x => (f x,g x)) := by
  obtain ⟨V,ho,hv,⟨L⟩⟩ := hf
  obtain ⟨D,hw,hd,⟨M⟩⟩ := hg
  exact ((L.restrict inter_subset_left).parallel (M.restrict inter_subset_right) (ho.inter hw)).mono
    (fun _ hx => ⟨hv hx,hd hx⟩)

end Code
end Hilbert16.Interior.Bridge
