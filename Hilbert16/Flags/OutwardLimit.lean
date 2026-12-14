module

public import Hilbert16.Flags.OutwardPool
public import Hilbert16.Flags.FirstRegister

@[expose] public section

/-! Centre limits survive taking the aggregate over the outer
samples. For all-order estimates, one order of slack gives
a prefactor independent of the individual sample. -/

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

variable {E : ∀ i : Fin (n+1),Set (Traced i (ι→ℂ) H)} {Q : L.Register bg y}
local notation "T" => (collect (L:=L) (bg:=bg) (y:=y) E)

theorem diagonal (hq : Q.Fewer (Register.first L M bg y))
    (he : ∀ i e,e ∈ E i → e.j.after =ᶠ[e.j.l] e.j.before) :
    ((T).register Q).Fewer (Register.first L M bg y) := by
  refine ⟨hq.1,?_⟩
  rintro k j (hj|⟨i,hi,ht⟩)
  · exact hq.2 k hj
  refine ⟨i,hi,?_,ht.1,true,ht.arrives⟩
  obtain ⟨e,h⟩ := ht.2
  have hh : ∀ᶠ x in (T).pool i,x.after=x.before := (gathered E).mpr (he i)
  exact (h.mono_right inf_le_left).eventually hh

variable {j : Junction n (ι→ℂ)} (h : (collect (L:=L) (bg:=bg) (y:=y) E).Projects i j)
include h

lemma Projects.limit {F : X → ℂ} {c : ℂ}
    (he : ∀ e ∈ E i,Tendsto (F ∘ e.j.after) e.j.l (𝓝 c)) : Tendsto (F ∘ j.after) j.l (𝓝 c) := by
  obtain ⟨a,ha⟩ := h.2
  intro s hs
  have ht : ∀ᶠ x in (T).pool i,F x.after ∈ s := (gathered E).mpr fun e he' => he e he' hs
  exact (ha.mono_right inf_le_left).eventually ht

lemma Projects.negative {D : Tree n Y (q+1)} {t : ℝ}
    (he : ∀ e ∈ E i,∀ d,Expansion.Estimate e.j.l (re ∘ e.j.phase) (Tree.crossingTerm e.j.after e.j.phase D t) d)
    (d : ℝ) : Expansion.Estimate j.l (re ∘ j.phase) (Tree.crossingTerm j.after j.phase D t) d := by
  obtain ⟨a,ha⟩ := h.2
  have ht : ∀ᶠ x in (T).pool i,‖Tree.crossingTerm TracePoint.after (TracePhase i) D t x‖ ≤
      Real.exp (0-d*(TracePhase i x).re) := by
    refine (gathered E).mpr fun e he' => ?_
    obtain ⟨K,hK⟩ := he e he' (d+1)
    filter_upwards [hK,e.phase,e.j.large.eventually_ge_atTop K] with x hx hp hk
    have hv := hx.trans (Real.exp_le_exp.mpr (by linarith : K-(d+1)*(re ∘ e.j.phase) x ≤ 0-d*(re ∘ e.j.phase) x))
    simpa only [Tree.crossingTerm,TracePhase,weight,comp_apply,Pi.mul_apply,hp,Junction.record] using hv
  refine ⟨0,?_⟩
  filter_upwards [(ha.mono_right inf_le_left).eventually ht,h.1] with x hx hp
  simpa only [Tree.crossingTerm,TracePhase,weight,comp_apply,Pi.mul_apply,hp,Junction.record] using hx

omit h
def Traced.Converges (e : Traced i Y H) (D : Tree n Y (n+1)) (c : ℂ) :=
    Tendsto ((D.centralBranch i.val).root ∘ e.j.after) e.j.l (𝓝 c) ∧
    ∀ t ∈ (D.centralBranch (i.val+1)).support.set,t < 0 → ∀ d,
      Expansion.Estimate e.j.l (re ∘ e.j.phase) (Tree.crossingTerm e.j.after e.j.phase (D.centralBranch (i.val+1)) t) d

theorem limits {D : Tree n Y (n+1)} {c : ℂ} (hq : Q.Limits D c)
    (he : ∀ i e,e ∈ E i → e.Converges D c) : ((T).register Q).Limits D c := by
  refine ⟨hq.active,?_,?_⟩
  · rintro i hi j (hj|⟨u,hu,hp⟩)
    · exact hq.edge i hi j hj
    have ht := Fin.ext hu
    subst u
    exact hp.limit (fun e he' => (he i e he').1)
  rintro i hi j (hj|⟨u,hu,hp⟩)
  · exact hq.exclude i hi j hj
  have ht := Fin.ext hu
  subst u
  exact fun t ht hv d => hp.negative (fun e he' => (he i e he').2 t ht hv) d

end Outward
end Hilbert16.Flags.Layout



