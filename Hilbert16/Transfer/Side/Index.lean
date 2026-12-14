module

public import Hilbert16.Flags.SideCollect

@[expose] public section

/-! With surplus in the requested order, constants depending
on a moving test are absorbed on its flank. -/

noncomputable section
namespace Hilbert16.Flags.Layout

open Transfer Generated Set Filter Topology
variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {A B U p : ℝ}
open scoped Classical

variable {i r : Fin (n+1)} {q : ℕ} {d : ℝ} {W : Point n Y → ℂ}

lemma side_surplus {e : ℝ} (hd : d < e)
    (h : ∀ᶠ A in atTop, ∀ {β : Type} {m : Filter β} [m.NeBot] {B U p : ℝ} (T : L.Moving m A B U p)
      {ord : β × ℂ → Y} {K : Set Y}, T.Inputs bg J K ord →
        Expansion.Estimate (T.flank i 0) (T.re i) (T.eval ord W) e) : Expansion.Estimate (L.sideFilter bg J i) (height i) W d := by
  refine ⟨0,?_⟩
  refine ⟨0,?_⟩
  filter_upwards [h] with A ha β m _ B U p T ord K h
  obtain ⟨C,hC⟩ := ha T h
  have hr := ((T.re_large i 0).mono_left (T.flank_le _ _)).const_mul_atTop (sub_pos.mpr hd)
  filter_upwards [hC,hr.eventually_ge_atTop C] with x hx hu
  exact hx.trans (Real.exp_le_exp.mpr (show C-e*T.re i x ≤ 0-d*T.re i x by linarith))

theorem SideFit.index_surplus {κ : Type} (a : Index κ) (D : κ → Tree n Y q)
    (hf : ∀ u, Expansion.Subexponential (L.sideFilter bg J i) (height i) (D u).root)
    (ha : ∀ d : ℝ, ∃ s : Finset κ, a.cut d ⊆ s ∧ Expansion.Estimate (L.sideFilter bg J i) (height i)
      (W - ∑ u ∈ s, Expansion.weight (coord i) (-(a.rate u)) * (D u).root) d) :
    L.SideFit bg J (a.node D W) i := by
  refine make fun d => ?_
  let Q := fun u => Expansion.weight (coord i) (-(a.rate u)) * (D u).root
  let k := L.sideFilter bg J i
  obtain ⟨s,hs,hg⟩ := ha d
  have ht : Expansion.Estimate k (height i) (∑ u ∈ s \ a.cut d,Q u) d := by
    refine Expansion.Estimate.sum fun u hu => ?_
    have hd := lt_of_not_ge fun hd => (Finset.mem_sdiff.mp hu).2 ((a.mem_cut _ _).mpr hd)
    have hh : Expansion.Estimate k (height i) (Expansion.weight (coord i) (-(a.rate u))) (a.rate u) :=
      Expansion.weight_bound (Eventually.of_forall fun _ => le_rfl)
    rw [show Q u = (D u).root * Expansion.weight (coord i) (-(a.rate u)) from mul_comm _ _]
    exact hh.mul_subexponential (hf _) hd
  have hh := hg.add ht
  rw [sideTail_index]
  change Expansion.Estimate k _ (W - ∑ u ∈ s, Q u + ∑ u ∈ s \ a.cut d, Q u) d at hh
  rwa [← Finset.sum_sdiff hs,add_comm (∑ u ∈ s \ a.cut d, Q u),sub_add_eq_sub_sub,sub_add_cancel] at hh

variable {P I : Type} [Fintype P] [Fintype I] {H : P → Space Y I ℂ → ℂ}

lemma side_child_generated (h : q+1 ≤ n+1) (a : Generators q P I)
    (ha : ∀ y ∈ J, ∀ p, AnalyticAt ℂ (H p) (y,0)) (hc : IsCompact J) :
    Expansion.Subexponential (L.sideFilter bg J (top h)) (height (top h))
      (Tree.generated ((Nat.le_succ q).trans h) a H).root := by
  let k := L.sideFilter bg J (top h)
  let χ := character (rawStack (Y := Y) h)
  let χ' := remaining χ
  have hh : χ' = character (rawStack (Y := Y) ((Nat.le_succ _).trans h)) := by
    unfold χ' χ; rw [remaining_character,rawStack_tail]
  have hu := a.inputs_small χ' (remaining_small (L.side_stack (J := J) bg h).small)
  let f := fun p (x : Point n Y) => H p (x.2,a.inputs χ' x)
  have he : (Tree.generated ((Nat.le_succ q).trans h) a H).root = ∑ p,f p * χ' (.ofAdd (a.shift p)) := by
    rw [generated_root,← hh]; funext x
    simp only [Generators.read,Finset.sum_apply,Pi.mul_apply,mul_comm,f]
  intro d hd
  rw [he]
  refine Expansion.Estimate.sum fun u _ => ?_
  obtain ⟨C,hC⟩ := bounded_compact (fun y hy => ha y hy u) hc (L.side_mem bg J (top h)) hu
  have hw : Expansion.Subexponential k (height (top h)) (f u) :=
    .bounded (hC.mono fun _ hx => hx.1) ((L.side_large bg J _ le_rfl).eventually_ge_atTop 0)
  have hz := L.side_character (J := J) bg h (Exponent.cons 0 (a.shift u)) (r := -d/2)
    (by change -d/2 < 0; linarith)
  exact hz.mul_subexponential hw (by linarith)

end Hilbert16.Flags.Layout
