module

public import Hilbert16.Flags.ActiveSite
public import Hilbert16.Flags.Differentiate.Frozen
public import Hilbert16.Flags.MaskRing

@[expose] public section

/-! Algebra operations on rows at a single buffer threshold. -/

noncomputable section
open Function Filter Set Topology Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout
open Complexify Transfer CauchyGreen Response
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n d : ℕ}
  {L : Layout f l n} {A B C M p : ℝ} {P : L.TargetFamily m B (Y := ι → ℂ)}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
  {Q : β → Gaussian.Request ι d} {i : Fin (n+1)}
  {S : RowFormula n (ι → ℂ)} {F : Point n (ι → ℂ) → ℂ}
  {G : Point n (ι → ℂ) → ℂ}
  [l.NeBot] (hc : L.FreezeContext M y bg)
include hc

theorem FrozenOn.const (c : ℂ) : L.FrozenOn M y bg i (fun _ => c) := by
  refine ⟨⟨fun _ => c,fun _ _ => c⟩,fun A hA β m d B C p P Q hP ht hp => ?_⟩
  filter_upwards [TestPath.small_parameters one_pos] with δ he
  obtain ⟨H,_⟩ := active_site hc.analytic hc.symm hc.fixed hA hP ht hp i he
  exact H.restore (.constant c) (.of_forall fun _ => .of_forall fun _ _ _ _ => rfl)

theorem FrozenOn.zero : L.FrozenOn M y bg i 0 := FrozenOn.const hc 0

theorem FrozenOn.add (h : L.FrozenOn M y bg i F) (h' : L.FrozenOn M y bg i G) :
    L.FrozenOn M y bg i (F+G) := by
  obtain ⟨S,hS⟩ := h
  obtain ⟨U,hU⟩ := h'
  let K : RowFormula n (ι → ℂ) := ⟨S.live+U.live,S.frozen+U.frozen⟩
  refine ⟨K,fun A hA β m d B C p P Q hP ht hp => ?_⟩
  filter_upwards [TestPath.small_parameters one_pos,hS A hA P hP ht hp,hU A hA P hP ht hp] with δ he hf hg
  obtain ⟨H,_⟩ := active_site hc.analytic hc.symm hc.fixed hA hP ht hp i he
  obtain ⟨p,hp⟩ := H.equivalent.mp hf
  obtain ⟨q,hq⟩ := H.equivalent.mp hg
  refine H.restore (S:=K) (p.add q) ?_
  filter_upwards [hp,hq] with x hp hq
  filter_upwards [hp,hq] with z hp hq a ha hy
  exact congrArg₂ (· + ·) (hp a ha hy) (hq a ha hy)

theorem FrozenOn.mul (h : L.FrozenOn M y bg i F) (h' : L.FrozenOn M y bg i G) :
    L.FrozenOn M y bg i (F*G) := by
  obtain ⟨S,hS⟩ := h
  obtain ⟨U,hU⟩ := h'
  let K : RowFormula n (ι → ℂ) := ⟨S.live*U.live,S.frozen*U.frozen⟩
  refine ⟨K,fun A hA β m d B C p P Q hP ht hp => ?_⟩
  filter_upwards [TestPath.small_parameters one_pos,hS A hA P hP ht hp,hU A hA P hP ht hp] with δ he hf hg
  obtain ⟨H,_⟩ := active_site hc.analytic hc.symm hc.fixed hA hP ht hp i he
  obtain ⟨p,hp⟩ := H.equivalent.mp hf
  obtain ⟨q,hq⟩ := H.equivalent.mp hg
  refine H.restore (S:=K) (p.mul q) ?_
  filter_upwards [hp,hq] with x hp hq
  filter_upwards [hp,hq] with z hp hq a ha hy
  exact congrArg₂ (· * ·) (hp a ha hy) (hq a ha hy)

theorem FrozenOn.sum {I : Type*} (s : Finset I) {V : I → Point n (ι → ℂ) → ℂ}
    (h : ∀ j ∈ s,L.FrozenOn M y bg i (V j)) : L.FrozenOn M y bg i (∑ j ∈ s,V j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using FrozenOn.zero (i:=i) hc
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self ..)).add hc (ih (fun b hb => h b (Finset.mem_insert_of_mem hb)))

end Hilbert16.Flags.Layout
