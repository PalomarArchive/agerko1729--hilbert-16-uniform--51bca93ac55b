module

public import Hilbert16.Interior.ContourAgreement

@[expose] public section

/-! # Real recovery of the original transfer by contour uniqueness -/

noncomputable section
open Set Function Filter Topology Metric
namespace Hilbert16.Interior.Contour

variable {Y P : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup P] [NormedSpace ℂ P] [NormedSpace ℝ P] [IsScalarTower ℝ ℂ P]
    (D : Transfer.RealForm Y P) {m n : ℕ} {C r R B : ℝ} {e up : Bool} {p : Y}
    {S : Profile m} {E : Profile n} {β : Amplitudes n}

theorem matchG {f : KernelArg Y n → ℝ} {g : Phase P (Amps n) → ℂ}
    {x : Links.Action.Point Y n} (hx : Links.Action.GoodG E up f r x)
    (hr : r ≤ R) (hg : Agrees D f g p R) (hp : dist x.1.1 p ≤ r)
    (hB : r ≤ B) (h : Admissible e C (realSite x.1.2.2))
    (hu : (G C E up g B).Safe (cast D x)) :
    (G C E up g B).finish (cast D x) = ↑(endpoint ((Additive.kernel E up).field f) x) := by
  let w := Links.Action.pathG E up f x
  have hs := hx.path.normalized
  rw [← hx.path.finish]
  refine hu.identify h.fraction_real.1 h.fraction_real.2 (congrArg Complex.ofReal hs.1)
    (fun t ht => (hx.path.bound t ht).trans hB)
    (w':=fun t => Links.Action.root E up f ((Links.Action.target x).1,t,w t)) (fun t ht => (hs.2 t ht).1) ?_
  intro i t ht
  let j := mark (fraction C x.1.2.2) up i t
  have hj := range_mark h.fraction_real.1 h.fraction_real.2 up i ht
  let a := Links.Action.values E up (Links.Action.weights E up) x.1.2.1 (Links.Action.Y x) j
  have hf := hg _ a (w j) (hp.trans hr) ((hx.slow _ hj).trans hr) ((hx.path.bound _ hj).trans hr)
  let v := realSite x.1.2.2
  let s := piece C v i
  change -s.2.1*↑(w j) + sign up (chargeG v s (side up t))*
    residue g (D.toC x.1.1) (slow E up v ((amps n).toC x.1.2.1) (clock v s (side up t))) ↑(w j) = _
  simp only [s,v,h.speed_real,h.factorG i ht up,h.valuesG i ht E up]
  change _ + _ * residue g (D.toC x.1.1) ((amps n).toC a) ↑(w j) =
    ↑(delta (fraction C x.1.2.2) i * (-Links.Action.length x.1.2.2*w j +
      Links.Action.rateG up (Links.Action.params x.1.2.2) j * (f (x.1.1,a,w j)-f (x.1.1,0,w j))))
  rw [hf]
  push_cast
  dsimp only [j]
  ring

theorem matchH {f : KernelArg (Y × Amplitudes m) n → ℝ} {g : Phase (P × Amps m) (Amps n) → ℂ}
    {x : Links.Action.Wide Y m n} (hx : Links.Action.GoodH S E β f r x)
    (hr : r ≤ R) (hg : Agrees (D.prod (amps m)) f g (p,0) R) (hp : dist x.1.1.1 p ≤ r)
    (hB : r ≤ B) (h : Admissible e C (realSite x.1.2.2))
    (hu : (H C S E β g B).Safe (cast (D.prod (amps m)) x)) :
    (H C S E β g B).finish (cast (D.prod (amps m)) x) =
      ↑(endpoint ((Additive.Annulus.kernel S E β).field f) x) := by
  let w := Links.Action.pathH S E β f x
  have hs := hx.path.normalized
  rw [← hx.path.finish]
  refine hu.identify h.fraction_real.1 h.fraction_real.2 (congrArg Complex.ofReal hs.1)
    (fun t ht => (hx.path.bound t ht).trans hB)
    (w':=fun t => Links.Action.layers S E β f ((Links.Action.target x).1,t,w t)) (fun t ht => (hs.2 t ht).1) ?_
  intro i t ht
  let j := mark (fraction C x.1.2.2) true i t
  have hj := range_mark h.fraction_real.1 h.fraction_real.2 true i ht
  let a := Links.Action.fastH E β x j
  let b := Links.Action.slowH S x j
  have hb : dist (x.1.1.1,b) (p,0) ≤ r := by
    rw [Prod.dist_eq,dist_zero_right]; exact max_le hp (hx.slow _ hj)
  have hf := hg _ a (w j) (hb.trans hr) ((hx.fast _ hj).trans hr) ((hx.path.bound _ hj).trans hr)
  let v := realSite x.1.2.2
  let s := piece C v i
  change -(0:ℂ)*↑(w j) + chargeH v s t *
    residue g (D.toC x.1.1.1,slow S true v ((amps m).toC x.1.1.2) (clock v s (side true t)))
      (fast E β v s ((amps n).toC x.1.2.1) t) ↑(w j) = _
  simp only [s,v,h.factorH i ht,h.valuesG i ht S true,h.valuesH i ht E β,neg_zero,zero_mul,zero_add]
  change _ * residue g ((D.prod (amps m)).toC (x.1.1.1,b)) ((amps n).toC a) ↑(w j) =
    ↑(delta (fraction C x.1.2.2) i * (Links.Action.length x.1.2.2 *
      Links.Action.rateH (Links.Action.params x.1.2.2) j * (f ((x.1.1.1,b),a,w j)-f ((x.1.1.1,b),0,w j))))
  rw [hf]
  push_cast
  dsimp only [j]
  ring

end Hilbert16.Interior.Contour

