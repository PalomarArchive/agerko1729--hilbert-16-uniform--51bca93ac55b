module

public import Hilbert16.Interior.BasicSets

@[expose] public section

/-! # Products of compactly presented families -/

noncomputable section
open Set
namespace Hilbert16.Projection

variable {α : Type}
variable {P X Y P' X' Y' E F : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup P'] [NormedSpace ℝ P'] [FiniteDimensional ℝ P']
  [NormedAddCommGroup X'] [NormedSpace ℝ X'] [FiniteDimensional ℝ X']
  [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] [FiniteDimensional ℝ Y']
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem margins_all {ι : Type} [Fintype ι] {U : ι → Domain E} {K : Set E}
    (hg : ∀ i j, AnalyticOnNhd ℝ ((U i).g j) K) :
    ∀ k, AnalyticOnNhd ℝ ((Domain.all U).g k) K := fun _ => hg _ _

theorem CompactData.prod {D : Datum P X Y} {D' : Datum P' X' Y'}
    {u : P × X → E} {v : P' × X' → F} {K : Set (P × X)} {L : Set (P' × X')}
    (hK : CompactData D u K) (hL : CompactData D' v L)
    (p : α → P) (q : α → P') :
    Basic (fun a => output D p u a ×ˢ output D' q v a) := by
  classical
  let W := (P × P') × (X × X')
  let H := fun z : W => (z.1.1,z.2.1)
  let M := fun z : W => (z.1.2,z.2.2)
  have hH (z) : AnalyticAt ℝ H z :=
    (analyticAt_fst.comp analyticAt_fst).prod (analyticAt_fst.comp analyticAt_snd)
  have hM (z) : AnalyticAt ℝ M z :=
    (analyticAt_snd.comp analyticAt_fst).prod (analyticAt_snd.comp analyticAt_snd)
  let A := H ⁻¹' K ∩ M ⁻¹' L
  have hA : IsCompact A := by
    let g := fun z : (P × X) × (P' × X') => ((z.1.1,z.2.1),(z.1.2,z.2.2))
    have he : A = g '' (K ×ˢ L) := by
      ext z
      constructor
      · exact fun h => ⟨(H z,M z),h,rfl⟩
      rintro ⟨z,h,rfl⟩
      exact h
    rw [he]
    exact (hK.compact.prod hL.compact).image (by unfold g; fun_prop)
  let T := fun b : Bool => if b then D.dom.pull H hH else D'.dom.pull M hM
  let U := Domain.all T
  have hU (z) : z ∈ U.U ↔ H z ∈ D.dom.U ∧ M z ∈ D'.dom.U := by
    rw [Domain.mem_all]
    constructor
    · exact fun h => ⟨h true,h false⟩
    rintro ⟨h,h'⟩ (_|_)
    · exact h'
    exact h
  have hu : U.U ⊆ A := fun z hz =>
    ⟨hK.inside ((hU z).mp hz).1,hL.inside ((hU z).mp hz).2⟩
  have hm : ∀ i, AnalyticOnNhd ℝ (U.g i) A := by
    apply margins_all
    rintro (_|_) j z hz
    · exact (hL.margins j _ hz.2).comp (hM z)
    exact (hK.margins j _ hz.1).comp (hH z)
  let f := fun z => (D.f (H z),D'.f (M z))
  let w := fun z => (u (H z),v (M z))
  have hf : AnalyticOnNhd ℝ f A := fun z hz =>
    ((hK.eqn _ hz.1).comp (hH z)).prod ((hL.eqn _ hz.2).comp (hM z))
  have hw : AnalyticOnNhd ℝ w A := fun z hz =>
    ((hK.analytic _ hz.1).comp (hH z)).prod ((hL.analytic _ hz.2).comp (hM z))
  let G := Datum.mk U f (fun z hz => hf z (hu hz))
  let r := fun a => (p a,q a)
  have he : (fun a => output D p u a ×ˢ output D' q v a) = output G r w := by
    ext a z
    constructor
    · rintro ⟨⟨x,hx,hex⟩,⟨y,hy,hey⟩⟩
      exact ⟨(x,y),⟨(hU _).mpr ⟨hx.1,hy.1⟩,Prod.ext hx.2 hy.2⟩,Prod.ext hex hey⟩
    rintro ⟨x,⟨hx,he⟩,rfl⟩
    obtain ⟨h,h'⟩ := (hU _).mp hx
    exact ⟨⟨x.1,⟨h,congrArg Prod.fst he⟩,rfl⟩,⟨x.2,⟨h',congrArg Prod.snd he⟩,rfl⟩⟩
  rw [he]
  exact .of_data _ _ _ A ⟨hA,hu,hf,hm,hw⟩

theorem Basic.prod {s : α → Set E} {t : α → Set F} (hs : Basic s) (ht : Basic t) :
    Basic (fun a => s a ×ˢ t a) := by
  obtain ⟨D,p,u,K,h⟩ := hs
  obtain ⟨D',q,v,L,h'⟩ := ht
  exact h.prod h' p q

theorem Basic.parameter [FiniteDimensional ℝ E] {p : α → E} {K : Set E}
    (hk : IsCompact K) (hp : ∀ a, p a ∈ K) : Basic (fun a => {p a}) := by
  let B : Domain (E × ℝ) := Domain.whole
  let f := B.tilted 0
  have hf (z) : AnalyticAt ℝ f z := B.analytic_tilted _ _ (mem_univ z)
  obtain ⟨R,hR⟩ := (hk.prod (isCompact_singleton (x := (0:ℝ)))).bddAbove_image
    (show ContinuousOn f _ from (continuous_iff_continuousAt.mpr fun z => (hf z).continuousAt).continuousOn)
  let g := fun z => R+1 - f z
  have hg (z) : AnalyticAt ℝ g z := analyticAt_const.sub (hf z)
  let U := B.restrict g (fun z _ => hg z)
  let G : Datum E ℝ ℝ := ⟨U,Prod.snd,fun _ _ => analyticAt_snd⟩
  let L := {z ∈ B.U | f z ≤ R+1}
  have hL : CompactData G Prod.fst L := by
    refine ⟨B.compact_sublevel _ _,fun _ hz => ⟨hz.1,(sub_pos.mp hz.2).le⟩,
      fun _ _ => analyticAt_snd,?_,fun _ _ => analyticAt_fst⟩
    intro i
    exact Fin.cases (fun z _ => hg z) (fun j => Fin.elim0 j) i
  have he : (fun a => {p a}) = output G p Prod.fst := by
    ext a y
    constructor
    · intro h
      have hb : f (p a,0) ≤ R := hR ⟨(p a,0),⟨hp a,mem_singleton _⟩,rfl⟩
      exact ⟨0,⟨⟨mem_univ _,sub_pos.mpr (hb.trans_lt (lt_add_one _))⟩,rfl⟩,h.symm⟩
    rintro ⟨z,_,rfl⟩
    exact mem_singleton _
  rw [he]
  exact .of_data _ _ _ L hL

end Hilbert16.Projection
