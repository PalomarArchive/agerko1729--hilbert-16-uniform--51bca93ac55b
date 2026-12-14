module

public import Hilbert16.Transfer.Slopes.Speed

@[expose] public section

/-! Angular limits for ratios with a released logarithmic gap. -/

noncomputable section

namespace Hilbert16.Flags.Layout.Moving

open Set Filter Topology Gluing

variable {α β : Type*} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p)
  {i j : Fin (n+1)} {k : ℕ} {O P : β → Set ℂ} {G F : β × ℂ → ℂ} {ε δ : ℝ}


open Transfer.Cluster
variable [m.NeBot] {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {ord : β × ℂ → Y}
  {t u v : Fin (n+1)} {T} (h : T.Inputs bg J K ord)
include h

lemma Inputs.phase_ratio (hA : 0 < A) (hc : Head (L.coeff v - L.coeff u) j)
    (hU : L.dep u) (hV : L.dep v) (hb : L.GapBuffer A) (hj : j ≤ i) (hi : i < Fin.last n) :
    PhaseLimit (T.points 0 (T.annulus i)) (T.breadth t) (T.Z u / T.Z v) 0 := by
  obtain ⟨M,hM⟩ := h.control
  let G := fun x : β × ℂ => T.b x.1 v x.2 - T.b x.1 u x.2
  have hg : ∀ᶠ x in T.points 0 (T.zone j), ‖G x‖ ≤ M+M := by
    filter_upwards [T.background_bound hM hV 0 j,T.background_bound hM hU 0 j] with x hv hu
    exact (norm_sub_le _ _).trans (add_le_add hv hu)
  have hv : ∀ᶠ x in T.points 0 (T.zone 0), |(G x).im| ≤ T.breadth t x := by
    filter_upwards [h.background,h.imaginary hV t (by norm_num : (0:ℝ)<1/2),
      h.imaginary hU t (by norm_num : (0:ℝ)<1/2)] with x hx hv hu
    unfold G
    rw [Complex.sub_im,← hx _ hU,← hx _ hV]
    exact (abs_sub _ _).trans (by linarith)
  refine (T.phase_exp _ hA hc (hb v u) hj hi hg (hv.filter_mono (T.zone_le (Fin.zero_le _) 0))).congr ?_
  refine .of_forall fun x => ?_
  change Complex.exp (-(T.layer _ _ x + G x)) = Complex.exp (T.logScale u x) / Complex.exp (T.logScale v x)
  rw [← Complex.exp_sub,T.log_rewrite hU,T.log_rewrite hV,T.layer_sub]
  congr 1
  unfold G
  ring

end Hilbert16.Flags.Layout.Moving

namespace Hilbert16.Transfer.Cluster.PhaseLimit
open Set Filter Topology
variable {α I : Type*} {l : Filter α} {b : α → ℝ} {v : I → α → ℂ} {r : I → ℝ}

lemma sum {s : Finset I} (h : ∀ i ∈ s, PhaseLimit l b (v i) (r i)) :
    PhaseLimit l b (∑ i ∈ s,v i) (∑ i ∈ s,r i) := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty,Finset.sum_empty]; exact const 0
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self _ _)).add (ih fun _ hj => h _ (Finset.mem_insert_of_mem hj))

end Hilbert16.Transfer.Cluster.PhaseLimit
