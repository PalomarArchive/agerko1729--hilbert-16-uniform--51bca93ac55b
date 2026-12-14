module

public import Hilbert16.Flags.DependentPoint
public import Hilbert16.Flags.MotionHol

@[expose] public section

/-! Signed complex expressions with their actual determination
on the staged trial points. Power factors may have either sign. -/

noncomputable section
open Set Function Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α Y : Type} {l : Filter α} {f : Frame α} {n : ℕ} (L : Layout f l n)
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] (bg : Fin (n+1) → Y → ℂ) (y : Y)

theorem interior_balanced : ∀ᶠ w in L.interiorFilter bg y,L.Balanced bg w := by
  refine ⟨univ,univ_mem,0,.of_forall fun _ β m _ B U p T ord K hi => ?_⟩
  have he := hi.background.filter_mono ((T.core_zone (Fin.last n) 0 ⟨one_pos,le_rfl⟩).trans (T.zone_le (Fin.zero_le _) 0))
  filter_upwards [he] with x hx
  have ht : T.point ord x = L.jointPoint bg (T.a x.1) (x.2,ord x) :=
    Prod.ext (funext fun i => congrArg Complex.exp (L.jointPath_at hx i).symm) rfl
  rw [ht];exact L.joint_balanced _ _ _

variable [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]

structure TestSigned (F : Point n Y → ℂ) : Prop where
  analytic : ∀ᶠ w in L.interiorFilter bg y,AnalyticAt ℂ F w
  tree : ∃ D,L.LocalSigned bg y D ∧ D.root =ᶠ[L.interiorFilter bg y] F

variable {L bg y} {F G : Point n Y → ℂ} {g : Y → ℂ}
omit [IsScalarTower ℝ ℂ Y] in
lemma Displaced.signed_core [ProperSpace Y] (h : L.Displaced bg y F g) : L.TestSigned bg y F := by
  obtain ⟨D,hd,hf,_⟩ := h.germ
  refine ⟨?_,D,hd.signed,hf⟩
  have ht := (tendsto_id.prodMk (tendsto_const_nhds (x := (0:Point n Y)))).eventually h.analytic_near
  simpa only [id_eq,add_zero] using ht

namespace TestSigned

omit [IsScalarTower ℝ ℂ Y] in
lemma transfer (h : L.TestSigned bg y F) (ha : ∀ᶠ w in L.interiorFilter bg y,AnalyticAt ℂ G w)
    (he : F =ᶠ[L.interiorFilter bg y] G) : L.TestSigned bg y G := by
  obtain ⟨D,hd,hf⟩ := h.tree
  exact ⟨ha,D,hd,hf.trans he⟩

lemma atom (e : Exponent (n+1)) (hg : AnalyticAt ℂ g y) : L.TestSigned bg y (powerFn e * (g ∘ Prod.snd)) := by
  let D := Tree.atom (le_rfl : n+1 ≤ n+1) e g
  have ha := hg.eventually_analyticAt
  have hc : AnalyticOnNhd ℂ g {z | AnalyticAt ℂ g z} := fun _ h => h
  refine ⟨((L.interiorFilter_snd bg y).eventually ha).mono (fun w h => (analytic_powerFn w e).mul (h.comp analyticAt_snd)),
    D,⟨_,ha,Development.atom e hc⟩,?_⟩
  rw [show D = _ from rfl,Tree.atom_root]
  exact .rfl

lemma ordinary (hg : AnalyticAt ℂ g y) : L.TestSigned bg y (g ∘ Prod.snd) := by
  have he : (powerFn (0:Exponent (n+1)) : Point n Y → ℂ) = 1 := by simp [powerFn]
  have h := atom (L := L) (bg := bg) 0 hg
  rwa [he,one_mul] at h

lemma const (a : ℂ) : L.TestSigned bg y (fun _ => a) :=
  ordinary (g := fun _ => a) analyticAt_const

omit [IsScalarTower ℝ ℂ Y] in
lemma add (h : L.TestSigned bg y F) (k : L.TestSigned bg y G) : L.TestSigned bg y (F+G) := by
  obtain ⟨U,⟨J,hj,hU⟩,hu⟩ := h.tree
  obtain ⟨V,⟨K,hk,hV⟩,hv⟩ := k.tree
  refine ⟨(h.analytic.and k.analytic).mono (fun _ hx => hx.1.add hx.2),
    U.plus V,⟨_,inter_mem hj hk,(hU.restrict inter_subset_left).plus (hV.restrict inter_subset_right)⟩,?_⟩
  rw [Tree.plus_root]; exact hu.add hv

omit [IsScalarTower ℝ ℂ Y] in
lemma mul (h : L.TestSigned bg y F) (k : L.TestSigned bg y G) : L.TestSigned bg y (F*G) := by
  obtain ⟨U,⟨J,hj,hU⟩,hu⟩ := h.tree
  obtain ⟨V,⟨K,hk,hV⟩,hv⟩ := k.tree
  refine ⟨(h.analytic.and k.analytic).mono (fun _ hx => hx.1.mul hx.2),
    U.product V,⟨_,inter_mem hj hk,(hU.restrict inter_subset_left).product (hV.restrict inter_subset_right)⟩,?_⟩
  rw [Tree.product_root]; exact hu.mul hv

lemma sum {ι : Type*} {F : ι → Point n Y → ℂ} (s : Finset ι) (h : ∀ i ∈ s,L.TestSigned bg y (F i)) :
    L.TestSigned bg y (∑ i ∈ s,F i) := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty];exact const 0
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun _ hx => h _ (Finset.mem_insert_of_mem hx))

lemma scale {i : Fin (n+1)} (hi : L.dep i) (hb : AnalyticAt ℂ (bg i) y) :
    L.TestSigned bg y (fun w => w.1 i) := by
  let e : Exponent (n+1) := toLex (fun j => -L.coeff i j.rev)
  let p := (ContinuousLinearMap.proj i : (Fin (n+1) → ℂ) →L[ℂ] ℂ).comp (ContinuousLinearMap.fst ℂ _ Y)
  refine (atom (L := L) (bg := bg) e hb.cexp).transfer (.of_forall fun w => p.analyticAt w) ?_
  filter_upwards [L.interior_balanced bg y] with w hw
  change Complex.exp (-∑ j : Fin (n+1),((-L.coeff i j.rev : ℝ):ℂ)*w.1 j.rev) * Complex.exp (bg i w.2) = w.1 i
  rw [hw i hi,Complex.exp_add]
  simp only [Complex.ofReal_neg,neg_mul,Finset.sum_neg_distrib,neg_neg]
  congr 2
  simpa using (Equiv.sum_comp Fin.revPerm (fun j : Fin (n+1) => (L.coeff i j:ℂ) * w.1 j))

end TestSigned
end Hilbert16.Flags.Layout

