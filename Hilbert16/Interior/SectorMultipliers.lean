module

public import Hilbert16.Interior.SectorAmplitude

@[expose] public section

/-! # Signed scale powers and their logarithmic factors -/

noncomputable section
namespace Hilbert16.Flags.Layout

open Transfer Generated Set Filter Topology
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {A B U p : ℝ}
open scoped Classical
namespace Canvas
open Moving
variable {r i t : Fin (n+1)} (P : L.Canvas bg J) {V : Point n Y → ℂ}
variable {β : Type} {m : Filter β} [m.NeBot] {T : L.Moving m A B U p} {ord : β × ℂ → Y}

variable [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] {P}
    {q : ℕ} {hq : q ≤ n+1} {W : Point n Y → ℂ} {g h : Y → ℂ}

omit [IsScalarTower ℝ ℂ Y] in
lemma Normal.mul (hv : P.Normal V hq g) (hw : P.Normal W hq h) : P.Normal (V*W) hq (g*h) :=
  hv.combine hw (F:=fun w => w.1*w.2) (fun _ _ => analyticAt_fst.mul analyticAt_snd)

omit [IsScalarTower ℝ ℂ Y] in
lemma Normal.add (hv : P.Normal V hq g) (hw : P.Normal W hq h) : P.Normal (V+W) hq (g+h) :=
  hv.combine hw (F:=fun w => w.1+w.2) (fun _ _ => analyticAt_fst.add analyticAt_snd)

lemma Normal.sum {I : Type} {s : Finset I} {v : I → Point n Y → ℂ} {u : I → Y → ℂ}
    (hv : ∀ j ∈ s,P.Normal (v j) hq (u j)) : P.Normal (∑ j∈s,v j) hq (∑ j∈s,u j) := by
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact P.ordinary (g:=fun _ => 0) (fun _ _ => analyticAt_const) _
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj,Finset.sum_insert hj]
    exact Normal.add (hv _ (Finset.mem_insert_self _ _)) (ih fun _ ht => hv _ (Finset.mem_insert_of_mem ht))

def logged (L : Layout f l n) (c : Fin (n+1) → ℝ) := ∀ j,c j ≠ 0 → L.dep j

def linear (c : Fin (n+1) → ℝ) (x : Point n Y) := ∑ j,(c j:ℂ)*x.1 j

omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] in
lemma linear_sub (c d : Fin (n+1) → ℝ) (x : Point n Y) : linear (c-d) x = linear c x-linear d x := by
  simp [linear,sub_mul,Finset.sum_sub_distrib]

omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] in
lemma linear_smul (s : ℝ) (c : Fin (n+1) → ℝ) (x : Point n Y) : linear (s • c) x = s*linear c x := by
  simp [linear,mul_assoc,Finset.mul_sum]

namespace Amplitude
variable (X : P.Amplitude) (hr : X.j < r)

include hr in
theorem before : P.Normal X.value r.isLt.le (fun _ => 0) :=
  (X.normal (le_prev hr)).lower ((Fin.zero_le _).trans_lt hr).ne'

include hr in
theorem coordinate (hd : L.dep i) (hi : i ≤ X.j) (ha : AnalyticOnNhd ℂ (bg i) J)
    (hs : P.Ready (X.c-L.coeff i)) :
    P.Normal (fun w => X.value w * w.1 i) r.isLt.le (fun _ => 0) := by
  have hb j (hj : X.j ≤ j) : L.coeff i j = 0 := (L.head_child hd).2 _ ((L.child_lt hd).trans_le (hi.trans hj))
  have he : Head (X.c-L.coeff i) X.j :=
    ⟨by simpa [hb _ le_rfl] using X.head.1,fun j hj => by simp [hb j hj.le,X.head.2 j hj]⟩
  let Y' : P.Amplitude := ⟨_,_,he,hs,fun y => X.unit y*Complex.exp (bg i y),fun y hy => (X.hol _ hy).mul (ha _ hy).cexp⟩
  refine (Y'.before hr).congr fun w hw => ?_
  change Complex.exp (-linear (X.c-L.coeff i) w)*(X.unit w.2 * Complex.exp (bg i w.2)) =
    Complex.exp (-linear X.c w)*X.unit w.2*w.1 i
  rw [linear_sub,neg_sub,sub_eq_add_neg,Complex.exp_add,hw _ hd,Complex.exp_add]
  unfold linear
  ring

include hr in
theorem logarithm (c : Fin (n+1) → ℝ) (hd : logged L c) (hi : ∀ j,c j ≠ 0 → j ≤ X.j)
    (ha : ∀ j,L.dep j → AnalyticOnNhd ℂ (bg j) J) (hs : ∀ j,P.Ready (X.c-L.coeff j)) :
    P.Normal (fun w => X.value w * linear c w) r.isLt.le (fun _ => 0) := by
  let F := fun j (w : Point n Y) => (c j:ℂ)*(X.value w*w.1 j)
  have he (j) : P.Normal (F j) r.isLt.le 0 := by
    by_cases hh : c j = 0
    · refine (P.ordinary (g:=fun _ => 0) (fun _ _ => analyticAt_const) r.isLt.le).congr ?_
      intro w hw; simp [F,hh]
    have hv := X.coordinate hr (hd _ hh) (hi _ hh) (ha _ (hd _ hh)) (hs j)
    exact (Normal.mul (P.ordinary (g:=fun _ => (c j:ℂ)) (fun _ _ => analyticAt_const) r.isLt.le) hv).change id
      fun _ => funext fun y => by simp
  have he := Normal.sum (s:=Finset.univ) (fun j _ => he j)
  rw [Finset.sum_const_zero] at he
  refine he.congr fun w _ => ?_
  simp only [Finset.sum_apply,F,linear,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

end Amplitude
end Canvas
end Hilbert16.Flags.Layout
