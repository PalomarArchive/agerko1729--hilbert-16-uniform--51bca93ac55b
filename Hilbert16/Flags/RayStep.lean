module

public import Hilbert16.Flags.RayWeights

@[expose] public section

/-! The junction is made with the phase of the selected
band. On the ray this has the prescribed real scale. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout.TestPath
open Expansion Gluing
variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {A B U p : ℝ}
  {D : L.TestPath a b A B U p drift} {i : Fin (n+1)} {ε : ℝ}
  {Y : Type} [Zero Y] {R : Bands Y} {w : List ℝ} {t M : ℝ} {I : Finset ℝ}


namespace Node
variable {W : Fin (n+1) → ℂ → ℂ} (H : D.Node R)

omit [Zero Y] in
lemma weight_pass (h : (D.collarData H.index).collars.IsolatedAt (W H.index) (R.band H.word) (R.child H.word) t) :
    ∀ᶠ ε in 𝓝[>] 0, Decays (far (L.goodCollar a b H.index ε)) (fun z => L.junctionWeight a b H.index z.re)
      (H.withWeight W t - R.child H.word t) := by
  filter_upwards [h,H.agrees] with ε h he
  obtain ⟨c,hc,X,hX⟩ := h
  refine ⟨c,hc,X,?_⟩
  filter_upwards [hX,he] with z hX he
  rw [Pi.sub_apply,withWeight,Pi.mul_apply,he]
  exact hX

theorem next_weight (hW : D.Weights W) (h : D.Incoming R H.index H.word t)
    (hs : (D.collarData H.index).collars.IsolatedAt (W H.index) (R.band H.word) (R.child H.word) t) :
    (D.chart R).Terminal H t ∨ ∃ H', (D.chart R).Next H t H' := by
  have hh := (small_parameters (by norm_num : (0:ℝ)<1/4)).and (H.weight_pass hs)
  by_cases hi : H.index = 0
  · obtain ⟨ε,⟨he,hs⟩,hb⟩ := (hh.and (h.bounded hi)).exists
    obtain ⟨J,hJ⟩ := D.finish (full he) (H.regular_weight hW t (full he)) hb hs
    exact .inl ⟨congrArg Fin.val hi,h.zero hi,_,J,H.real_weight hW _,hJ⟩
  obtain ⟨hv,hF⟩ := h.next hi
  obtain ⟨ε,⟨he,hs⟩,hε⟩ := (hh.and hF.extend).exists
  have hj := prev_lt hi
  have hl : (H.word ++ [t]).length + (prev H.index).val = n := by
    have h := H.length
    change H.index.val-1 < H.index.val at hj
    simp only [List.length_append,List.length_singleton,prev]
    omega
  let H' : D.Node R := ⟨prev H.index,H.word ++ [t],hl,hv,_,hε he
    (H.regular_weight hW t (full he)) hs,D.patch_match hj.le (full he)⟩
  refine .inr ⟨H',hj,?_,?_,D.patch_match le_rfl (full he),?_⟩
  · intro e
    change R.array ((H.word ++ [t]) ++ e) = _
    rw [List.append_assoc]
    rfl
  · exact (D.patch_ray (i := H.index) (G := H.withWeight W t) (F := R.child H.word t) he).and
      (H.real_weight hW t) |>.mono fun _ h => h.1.trans h.2
  · exact H'.regular.targets hi rfl


end Node

end Hilbert16.Flags.Layout.TestPath
