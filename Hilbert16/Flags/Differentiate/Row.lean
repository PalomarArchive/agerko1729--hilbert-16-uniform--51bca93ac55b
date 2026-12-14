module

public import Hilbert16.Flags.Differentiate.Read
public import Hilbert16.Flags.Differentiate.Border

@[expose] public section

/-! Identify the differentiated transition with the ordinary
weighted transition of the new tree. -/

noncomputable section
open Function Set Filter Topology Complex
open scoped Classical ComplexConjugate
namespace Hilbert16.Flags.Layout
open Transfer Complexify
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n q : ℕ} {L : Layout f l n}
  {M A : ℝ} {y : ι → ℝ} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {J : Set (ι→ℂ)}
  {i : Fin (n+1)} {F : Point n (ι→ℂ) → ℂ} {D E : Tree n (ι→ℂ) q} {h : q ≤ n+1}

attribute [local irreducible] sampleBorder
variable {D : Tree n (ι→ℂ) (q+1)} {h : q+1 ≤ n+1}
  {side : Bool}
local notation "i₀" => top h
local notation "ℬ" => L.sampleBorder y bg i₀ side

lemma FrozenTree.previous (hd : L.FrozenTree M y bg D h) (t : ℝ) (hi : top h ≠ 0) :
    L.FrozenOn M y bg (prev (top h)) (D.next t).root := by
  cases q with
  | zero => exact (hi rfl).elim
  | succ q => exact (hd.2 t).1

theorem differentiatedTree_transition [l.NeBot] (hc : L.FreezeContext M y bg)
    (hJ : J ∈ 𝓝 (lift y)) (hd : D.Legal J) (hf : L.FrozenTree M y bg D h)
    (he : Support.Transitions ℬ (height i₀) D.root D.support (sidePiece i₀ D)) (v : ι → ℂ) :
    Support.Transitions ℬ (height i₀) (L.differentiatedTree bg (0,v) D h).root
      (L.differentiatedTree bg (0,v) D h).support (sidePiece i₀ (L.differentiatedTree bg (0,v) D h)) := by
  have hn : ∀ t ∈ D.support.set,i₀ ≠ 0 → ∃ S,∀ᶠ A in atTop,L.RowFreezes bg y A (prev i₀) (D.next t).root S :=
    fun t _ hi => (hf.previous t hi).late
  have hh := (sense_transition hc.analytic hc.symm v (i:=top h) rfl hJ hd hf.1.late hn he).1
  have hm (t : ℝ) (ht : t ∈ D.support.set) : sidePiece i₀ (L.differentiatedTree bg (0,v) D h) t =ᶠ[ℬ]
      Response.sense L bg (0,v) (sidePiece i₀ D t) := by
    have hu := sample_regular (side:=side) v hc.analytic hc.symm (i:=top h) rfl hJ hd hf.1.late hn ht
    filter_upwards [hu,sample_balanced,sample_analytic hc.analytic,sample_center.eventually hJ] with w hw hb ha hj
    exact L.differentiatedTree_piece bg (0,v) h rfl hd hj hb ha ht hw.2
  rw [differentiatedTree_root,differentiatedTree_support]
  intro d
  obtain ⟨C,hC⟩ := hh d
  refine ⟨C,?_⟩
  filter_upwards [hC,(eventually_all_finset (D.support.cut d)).mpr fun t ht => hm _ (Support.mem_cut.mp ht).1]
    with w hw he
  simp only [Pi.sub_apply,Finset.sum_apply] at hw ⊢
  rw [Finset.sum_congr rfl he];exact hw

end Hilbert16.Flags.Layout
