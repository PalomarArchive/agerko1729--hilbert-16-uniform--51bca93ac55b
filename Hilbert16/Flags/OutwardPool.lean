module

public import Hilbert16.Flags.Outward
public import Hilbert16.Flags.Intrinsic.RegisterLimits

@[expose] public section

/-! The supremum is taken after the complex parameter and
both restored values have been recorded. Negative rows have
all orders, so their constants may depend on the family. -/

noncomputable section
open Function Set Filter Topology Complex
namespace Hilbert16.Flags.Layout
open Transfer
variable {α β ι H : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n q : ℕ}
    {L : Layout f l n} {M A B U p : ℝ} {i : Fin (n+1)} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
local notation "Y" => (ι → ℂ)
local notation "X" => Point n (ι → ℂ)
local notation "Ω" => TracePoint n (ι → ℂ) H
attribute [local irreducible] sampleBorder
namespace Outward
open Expansion

structure Traced (i : Fin (n+1)) (Y' H : Type) where
  j : Junction n Y'
  tag : j.ι → H
  phase : j.phase =ᶠ[j.l] coord i ∘ j.before

variable (E : ∀ i : Fin (n+1),Set (Traced i (ι→ℂ) H))
def gather (i : Fin (n+1)) := ⨆ e ∈ E i,map (e.j.record e.tag) e.j.l

omit [Fintype ι] in
lemma gathered {P : Ω → Prop} : (∀ᶠ x in gather E i,P x) ↔ ∀ e ∈ E i,∀ᶠ x in e.j.l,P (e.j.record e.tag x) := by
  simp only [gather,eventually_iSup,eventually_map]

def collect : L.Outward bg y H where
  pool := gather E
  rises i := tendsto_atTop.mpr fun C => (gathered E).mpr fun e _ =>
    ((e.j.large.eventually_ge_atTop C).and e.phase).mono fun x hx => by
      change C ≤ (coord i (e.j.before x)).re
      simpa only [comp_apply,hx.2] using hx.1

variable (S : L.Outward bg y H) (Q : L.Register bg y)
lemma extra : Q.Fewer (S.register Q) := ⟨fun _ _ h => h,fun _ _ => Or.inl⟩

variable {S Q}
lemma fewer {R : L.Outward bg y H} {Q' : L.Register bg y}
    (hr : ∀ i,R.pool i ≤ S.pool i) (hQ : Q'.Fewer Q) : (R.register Q').Fewer (S.register Q) := by
  refine ⟨hQ.1,?_⟩
  rintro q j (hj|⟨i,hi,he,t,ht⟩)
  · exact .inl (hQ.2 q hj)
  exact .inr ⟨i,hi,he,t,ht.mono_right (inf_le_inf_right _ (hr i))⟩

variable (L bg y)
lemma collect_mono {E' : ∀ i : Fin (n+1),Set (Traced i Y H)} (he : ∀ i,E' i ⊆ E i) (i : Fin (n+1)) :
    ((collect (L:=L) (bg:=bg) (y:=y) E').pool i) ≤ (collect (L:=L) (bg:=bg) (y:=y) E).pool i :=
  fun _ ht => (gathered E').mpr fun e h => (gathered E).mp ht e (he _ h)

variable {E L bg y}
local notation "T" => (collect (L:=L) (bg:=bg) (y:=y) E)
lemma enters {e : Traced i Y H} (he : e ∈ E i) : Tendsto (e.j.record e.tag) e.j.l ((T).pool i) :=
  fun _ hv => (gathered E).mp hv e he

lemma ends {J : Set Y} (hQ : Q.EndsIn J) (hE : ∀ e ∈ E 0,∀ᶠ x in e.j.l,(e.j.after x).2 ∈ J) :
    ((T).register Q).EndsIn J := by
  rintro j (hj|⟨i,hi,hp,t,ht⟩)
  · exact hQ j hj
  have h₀ : i=0 := Fin.ext hi
  subst i
  have h : ∀ᶠ x in (T).pool 0,x.after.2 ∈ J := (gathered E).mpr hE
  exact (ht.mono_right inf_le_left).eventually h

end Outward
end Hilbert16.Flags.Layout


