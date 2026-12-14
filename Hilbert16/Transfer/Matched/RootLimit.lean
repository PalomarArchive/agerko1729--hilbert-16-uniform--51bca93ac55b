module

public import Hilbert16.Transfer.Matched.Read
public import Hilbert16.Transfer.Matched.Charge
public import Hilbert16.Transfer.Matched.Integral

@[expose] public section

/-! Limit of the leading charge of the root transfer. -/

noncomputable section
open Set Function Filter Topology Metric
namespace Hilbert16.Interior.Contour
variable {C : ℝ}

open Transfer.Sector.Root
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P] {p : P} {n : ℕ} {E : Profile n}
  {up : Bool} {U : Mesh (Fin n)} {f : Phase P (Amps n) → ℂ} {R : ℝ}
namespace Focus
variable {α : Type*} {l : Filter α} {κ : α → ℝ} {x : α → Input P n} {e : α → Bool} {a : α → ℂ}
  {e₀ : Bool} {q₀ : Option ℂ} {F : Source U p f} {y : Phase P (Amps n)} {u : ℂ}
  (B : Focus l (fun i => (x i).2.2) e e₀ q₀ 1 U.s)
  (D : Escapes l κ (fun i => (x i).2.2))
  (ht : ∀ᶠ i in l,Regular F E up (e i) C R (κ i) (x i))
  (hy : Tendsto (fun i => background (x i)) l (𝓝 y)) (hp : y∈F.J)
open Transfer.Sector.LogCircle (Near)
include B D ht hy hp

theorem spot (out : Bool) {z : α → ℂ} (hz : Tendsto z l (𝓝 u)) (hu : ‖u‖<2) :
    Tendsto (fun i => mspot F (e i) (κ i) (x i) out (z i)) l (𝓝 (cspot F e₀ q₀ y out u)) := by
  have hv : (y,0,1,u)∈box F.J := ⟨hp,by norm_num,by norm_num,by norm_num,hu⟩
  have hh := B.mread D (ht.mono (fun _ h => ⟨h.track,h.last⟩)) U.pos U.small (F.scene.rows .value out)
    (open_box F.scene.openJ) out (ht.mono (fun _ h => (h.point_home out (z:=0) (by simp)).toRange.side))
    hv (B.args out hy hz)
  simp only [mspot,mpie,Role.offset,Nat.cast_zero,cspot,cpie]
  exact hh

theorem nearG [l.NeBot] (out : Bool) : Near (cspot F e₀ q₀ y out) := by
  constructor
  · intro z hz
    have hv : (y,0,1,z)∈box F.J := ⟨hp,by norm_num,by norm_num,by norm_num,by dsimp; linarith⟩
    exact (B.analytic (F.scene.rows .value out) (open_box F.scene.openJ) hv out).comp_of_eq
      (analyticAt_const.prod (analyticAt_const.prod (analyticAt_const.prod analyticAt_id))) rfl
  intro z hz
  have hf := B.spot D ht hy hp out (u:=z) tendsto_const_nhds (by linarith)
  refine le_of_tendsto ((hf.sub_const z).norm) ?_
  filter_upwards [ht,D.approach.windowG F] with i hi hw
  exact (hi.mnear hw out).small z hz

theorem coeffG (b : ℂ) :
    Tendsto (fun i => mcoeffG F up (e i) (κ i) (x i) (a i) 0) l (𝓝 (ccoeffG F up e₀ q₀ y b 0)) := by
  by_cases hn : l=⊥
  · rw [hn]; exact tendsto_bot
  have : l.NeBot := ⟨hn⟩
  have h := B.nearG D ht hy hp up
  have hu : ∀ᶠ i in l,Near (mspot F (e i) (κ i) (x i) up) ∧ ‖(0:ℂ)‖ ≤ 1/6 := by
    filter_upwards [ht,D.approach.windowG F] with i hi hw
    exact ⟨hi.mnear hw up,by norm_num⟩
  refine (h.limit (a:=0) (by norm_num) hu tendsto_const_nhds (fun z hz => ?_)).const_mul (F.D.r:ℂ)
  have hv : Tendsto (Prod.fst : α × ℂ → α) (l ×ˢ 𝓝 z) l := tendsto_fst
  exact (B.comp hv).spot (x:=x ∘ Prod.fst) (D.comp hv) (hv.eventually ht) (hy.comp hv) hp up tendsto_snd
    (by linarith [Transfer.Sector.LogCircle.rim_norm hz])

theorem root (hr : R ≤ F.D.r/8) (hb : ∀ᶠ i in l, (G C E up f R).Safe (x i,a i) ∧ ‖a i‖ ≤ R) (b : ℂ) :
    Tendsto (fun i => (G C E up f R).finish (x i,a i)) l (𝓝 (ccoeffG F up e₀ q₀ y b 0)) := by
  have he := (D.approach.root hr ht hb 0).zero (by norm_num)
  simp only [mtrG,zero_add,Finset.sum_range_one,pow_zero,one_mul] at he
  exact limit_of_error he (B.coeffG D ht hy hp b)

end Focus
end Hilbert16.Interior.Contour

