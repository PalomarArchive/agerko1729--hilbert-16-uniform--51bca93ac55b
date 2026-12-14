module

public import Hilbert16.Interior.SectorRun

@[expose] public section

/-! # Arithmetic on bounded transfer coefficients -/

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

open Function Metric
variable {X : Type} {S : Set X} {q : ℕ} {hq : q ≤ n+1} {a : Filter (Point n Y)}
    [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] {W : Point n Y → ℂ} {g h : Y → ℂ}

variable {P}
namespace Track
lemma const (z : ℂ) : P.Track a (fun _ => z) hq (fun _ => z) :=
  (P.ordinary (g:=fun _ => z) (fun _ _ => analyticAt_const) _).track

variable (hv : P.Track a V hq g)
include hv
omit [IsScalarTower ℝ ℂ Y] in
lemma same (he : ∀ y,g y=h y) : P.Track a V hq h := by rw [← funext he]; exact hv

omit [IsScalarTower ℝ ℂ Y] in
lemma sub (hw : P.Track a W hq h) : P.Track a (V-W) hq (g-h) :=
  hv.combine hw (F:=fun x => x.1-x.2) fun _ _ => analyticAt_fst.sub analyticAt_snd
omit [IsScalarTower ℝ ℂ Y] in
lemma div (hw : P.Track a W hq h) (he : ∀ y∈J,h y ≠ 0) : P.Track a (V/W) hq (g/h) :=
  hv.combine hw (F:=fun x => x.1/x.2) fun _ hy => analyticAt_fst.div analyticAt_snd (he _ hy)
omit [IsScalarTower ℝ ℂ Y] in
lemma pow (k : ℕ) : P.Track a (V^k) hq (g^k) :=
  hv.map (F:=fun x => x^k) fun _ _ => analyticAt_id.fun_pow k
omit [IsScalarTower ℝ ℂ Y] in
lemma neg : P.Track a (-V) hq (-g) := hv.map (F:=Neg.neg) fun _ _ => analyticAt_id.neg
omit [IsScalarTower ℝ ℂ Y] in
lemma cexp : P.Track a (Complex.exp ∘ V) hq (Complex.exp ∘ g) :=
  hv.map fun _ _ => analyticAt_id.cexp
omit [IsScalarTower ℝ ℂ Y] in
lemma clog (hp : ∀ y∈J,g y ∈ Complex.slitPlane) : P.Track a (Complex.log ∘ V) hq (Complex.log ∘ g) :=
  hv.map fun _ hy => analyticAt_clog (hp _ hy)

theorem change_open (ho : IsOpen J) (hm : ∀ᶠ w in a,w.2∈J) (he : EqOn g h J) : P.Track a V hq h :=
  hv.change hm (fun _ hy => (hv.analytic _ hy).congr ((ho.eventually_mem hy).mono fun _ hy => he hy)) he

omit hv
lemma sum {I : Type} {s : Finset I} {v : I → Point n Y → ℂ} {u : I → Y → ℂ}
    (h : ∀ j∈s,P.Track a (v j) hq (u j)) :
    P.Track a (fun w => ∑ j∈s,v j w) hq (fun y => ∑ j∈s,u j y) := by
  induction s using Finset.induction with
  | empty => simpa only [Finset.sum_empty] using (const (P:=P) (a:=a) (hq:=hq) 0)
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h _ (Finset.mem_insert_self _ _)).add (ih fun _ ht => h _ (Finset.mem_insert_of_mem ht))

end Track
end Canvas
end Hilbert16.Flags.Layout
