module

public import Hilbert16.Flags.ProfileOrders

@[expose] public section

/-! A new center on the same system of independent scales.
Provided the scale changes vanish, the signed presentations of
the bounded backgrounds suffice to recover the scale changes. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion.StateGraph
open Flags Layout Elimination Complexify Box.GermRing
variable {α β : Type} {D : System α} {V : System β} {B E J : Box}
  {G : StateGraph D B} {H : StateGraph D E} {I : StateGraph V J}
  {bh : Fin (V.n+1) → ComplexSpace J.Y → ℂ}
  {p : J.X × J.Y → B.X × B.Y} {q : J.X × J.Y → E.X × E.Y}

lemma background_limit (G : StateGraph D B) (i : Fin (D.n+1)) :
    Tendsto (D.bg i ∘ G.state) B.nearby (𝓝 (D.bg i G.c)) :=
  (D.bg_analytic i G.c).continuousAt.tendsto.comp
    (Box.tendsto_nearby G.target (G.analytic.mono fun _ hx => hx.continuousAt))

lemma Linked.ordinary_background {bd} (h : H.Linked bd)
    (hi : I.Linked bh) (ht : Tendsto q J.nearby E.nearby)
    (hs : ∀ t : E.Y →L[ℝ] ℝ,(t ∘ Prod.snd) ∘ q ∈ (I.presented bh).ring)
    {i : Fin (D.n+1)} (hd : D.M.dep i) :
    (D.bg i ∘ H.state) ∘ q ∈ (I.presented bh).ring := by
  obtain ⟨s,hu,he⟩ := h.probe.independent h.analytic i hd
  have hv := (Box.tendsto_nearby tendsto_snd (.of_forall fun _ => continuousAt_snd)).comp ht
  exact (I.presented bh).germ (Operates.apply hi.probe.operates hs hv hu) (he.symm.comp_tendsto ht)

variable (hi : I.Linked bh) (P : G.chart.Slide I bh p)
  (hq : Tendsto q J.nearby E.nearby)
  (he : (Prod.fst ∘ H.push) ∘ q =ᶠ[J.nearby] (Prod.fst ∘ G.push) ∘ p)
  (ht : ∀ i,Tendsto (H.W.Z i ∘ q - G.W.Z i ∘ p) J.nearby (𝓝 0))
  (hs : ∀ i,D.M.dep i → (D.bg i ∘ H.state) ∘ q ∈ (I.presented bh).ring)
include hi P hq he ht hs

lemma Linked.exchange_offset (i : Fin (D.n+1)) :
    H.W.Z i.rev ∘ q - G.W.Z i.rev ∘ p ∈ (I.presented bh).ring := by
  let S := I.presented bh
  let f := fun (j : Fin (D.n+1)) => H.W.Z j.rev ∘ q - G.W.Z j.rev ∘ p
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    by_cases hd : D.M.dep i
    · let a := ∑ j,D.M.coeff i j • f j
      have ha : a ∈ S.ring := by
        refine S.ring.sum_mem (fun j _ => ?_)
        by_cases hj : D.M.coeff i j = 0
        · rw [hj,zero_smul]; exact S.ring.zero_mem
        exact S.ring.mul_mem (S.constants _) (ih _ ((D.M.coeff_le_child hj).trans_lt (D.M.child_lt hd)))
      have hb : Tendsto a J.nearby (𝓝 0) := by
        have hk := tendsto_finsetSum Finset.univ (fun j _ => (ht j.rev).const_smul (D.M.coeff i j))
        simp only [smul_zero,Finset.sum_const_zero] at hk
        refine hk.congr' (.of_forall fun w => ?_)
        simp only [a,f,Finset.sum_apply,Pi.smul_apply]
      let v := a + ((D.bg i ∘ H.state) ∘ q - (D.bg i ∘ G.state) ∘ p)
      have hv : v ∈ S.ring := S.ring.add_mem ha (S.ring.sub_mem (hs i hd) (hi.background_read P hd))
      have hc : Tendsto v J.nearby (𝓝 (0+(D.bg i H.c-D.bg i G.c))) :=
        hb.add (((H.background_limit i).comp hq).sub ((G.background_limit i).comp P.ambient))
      let t : (Unit → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj ()
      have hf : (fun w => Real.exp (v w)-1) ∈ S.ring := hi.probe.operates
        (F := fun w _ => v w) (b := fun _ => 0+(D.bg i H.c-D.bg i G.c)) (s := fun w => Real.exp (t w)-1)
        (fun _ => hv) (tendsto_pi_nhds.mpr fun _ => hc) ((t.analyticAt _).rexp.sub analyticAt_const)
      have hg : G.W.Z i.rev ∘ p ∈ S.ring := by
        have hm := S.ring.add_mem (P.offset i) (hi.dependent_value ((rateSlide P).dep i hd))
        exact S.germ hm (.of_forall fun _ => sub_add_cancel _ _)
      refine S.germ (S.ring.mul_mem hg hf) (.of_forall fun w => ?_)
      simp only [v,a,f,W,System.W,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,comp_apply,Fin.rev_rev,
        Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_sub,Finset.sum_sub_distrib,D.dependent hd,push,
        mul_one,← Real.exp_add]
      congr 2
      ring
    refine S.germ S.ring.zero_mem (he.mono fun w hw => ?_)
    simp only [W,System.W,Pi.sub_apply,comp_apply,Fin.rev_rev,D.free_node hd,Pi.zero_apply]
    exact (sub_eq_zero.mpr (congrFun hw _)).symm

def Linked.exchange (hg : Tendsto q J.ranges E.ranges)
    (ho : ∀ t : E.Y →L[ℝ] ℝ,(t ∘ Prod.snd) ∘ q ∈ (I.presented bh).ring) :
    H.chart.Slide I bh q where
  ambient := hq
  goes := hg
  index := P.index
  inc := P.inc
  dep i h := P.dep i ((G.positive_iff i).mpr ((H.positive_iff i).mp h))
  offset i := (I.presented bh).germ
    ((I.presented bh).ring.add_mem (hi.exchange_offset P hq he ht hs i) (P.offset i))
    (.of_forall fun _ => sub_add_sub_cancel _ _ _)
  small i := by
    have hw := (ht i.rev).add (P.small i)
    rw [zero_add] at hw
    exact hw.congr' (.of_forall fun _ => sub_add_sub_cancel _ _ _)
  ordinary := ho

end Hilbert16.Insertion.StateGraph

