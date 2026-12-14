module

public import Hilbert16.Flags.Segment.Overlap
public import Hilbert16.Flags.Segment.Growth

@[expose] public section

/-! A receding target on a complex trial inherits the needed
jet bounds from the moving row tests. -/

noncomputable section
open Set Filter Function Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.TargetFamily
open Response TrialSegment Implicit Gaussian Complexify Transfer
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {k : Filter γ}
  {f : Frame α} {n d : ℕ} {B A p C : ℝ} {L : Layout f l n}
  {y : ι → ℝ} {Q : β → Gaussian.Request ι d} {i j : Fin (n+1)}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {P : L.TargetFamily m B (Y:=ι → ℂ)}

variable (h : P.TargetJets bg Q) (ht : Gaussian.Request.Receding Q y C m)
  (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ j,L.dep j → bg j (conj ∘ z) = conj (bg j z))
  (hp : 2 ≤ p) {side : Bool} {v : ι → ℂ} {q : β → Point n (ι→ℂ)} {c : β → ℂ}
local notation "ℬ" => P.border p i side
local notation "U" => (height i ∘ P.point)
variable (hu : Tendsto (height i ∘ P.point) (P.border p i side) atTop)
  (he : P.point =ᶠ[P.border p i side] fun x => L.trialPoint bg v (q x) (c x))

abbrev alongTrial (hu : Tendsto U ℬ atTop) (bg : Fin (n+1) → (ι→ℂ) → ℂ)
    (q : β → Point n (ι→ℂ)) (v : ι→ℂ) (c : β → ℂ) : Probe (Point n (ι→ℂ)) where
  I := β
  l := ℬ
  z := coord i ∘ P.point
  large := hu
  sample w := L.trialPoint bg v (q w)
  anchor := c

include h ht hu he in
theorem TargetJets.along_value : Tendsto (Prod.snd ∘ (alongTrial hu bg q v c).point) ℬ (𝓝 (lift y)) :=
  ((ht.target_limit.congr' h.target).mono_left (P.border_le ..)).congr' (he.fun_comp _)

include h ht hg he in
theorem TargetJets.along_sampling (ho : Overlap L i P.point ℬ) (hj : j ≤ i) : Sampling L bg j (alongTrial hu bg q v c) := by
  have ha : ∀ᶠ t in 𝓝 (lift y),∀ j,L.dep j → AnalyticAt ℂ (bg j) t :=
    eventually_all.mpr fun j => by
      by_cases hj : L.dep j
      · exact (hg _ hj).eventually_analyticAt.mono fun _ h _ => h
      exact .of_forall fun _ h => (hj h).elim
  obtain ⟨K,hK,hK',ha'⟩ := exists_compact_subset isOpen_interior (mem_interior_iff_mem_nhds.mpr ha)
  exact Sampling.trial L bg j (alongTrial hu bg q v c) q v rfl hK (fun j hj _ h => interior_subset (ha' h) j hj)
    ((h.along_value ht hu he).eventually (mem_interior_iff_mem_nhds.mp hK'))
    (fun k hk => (ho.slow k (hk.trans hj)).congr (he.fun_comp (coord k)))

include h ht hu he in
theorem TargetJets.along_ends {D : Tree n (ι→ℂ) 0} {J : Set (ι→ℂ)}
    (hJ : J ∈ 𝓝 (lift y)) (hd : D.Legal J) (N : ℕ) :
    Response.Orders ℬ U 0 N c (fun x => D.root ∘ L.trialPoint bg v (q x)) := by
  obtain ⟨K,hK,hK',ha'⟩ := exists_compact_subset isOpen_interior (mem_interior_iff_mem_nhds.mpr hJ)
  have hf : D.Legal K := by
    cases D with
    | pair F => exact fun s _ h => hd s _ (interior_subset (ha' h))
  have hh := ends L bg (alongTrial hu bg q v c) q v rfl hK hf ((h.along_value ht hu he).eventually (mem_interior_iff_mem_nhds.mp hK'))
  exact ⟨hh.smooth N,fun k _ => hh.growth k⟩

variable [l.NeBot] [m.NeBot]
include h ht hg hs hp he in
theorem TargetJets.along_frozen {F : Point n (ι→ℂ) → ℂ} {S : RowFormula n (ι→ℂ)}
    (hj : j = i ∨ j = prev i) (hr : ∀ᶠ A in atTop,L.RowFreezes bg y A j F S) (N : ℕ) :
    FreezesAt L bg j (alongTrial hu bg q v c) P.place N F := by
  obtain ⟨M,hM⟩ := L.exists_fixed
  obtain ⟨A,hA,hA'⟩ := (hr.and (eventually_ge_atTop M)).exists
  obtain ⟨_,T,_⟩ := h.fixedTest ht hg hs hM hA' univ_mem 0 hp
  have hd : ∀ᶠ δ in 𝓝[>] (0:ℝ),δ ∈ Ioc 0 1 :=
    Filter.Eventually.and self_mem_nhdsWithin ((eventually_le_nhds one_pos).filter_mono nhdsWithin_le_nhds)
  obtain ⟨δ,hδ,hr⟩ := (hd.and (hA P h ht hp)).exists
  obtain ⟨r,_,C,hC⟩ := hr N
  refine ⟨S,r,C,?_⟩
  filter_upwards [hC.filter_mono (T.border_part i side hδ hj),he] with x hx he
  rwa [he] at hx

end Hilbert16.Flags.Layout.TargetFamily
