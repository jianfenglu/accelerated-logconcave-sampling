import ColdStartV13.VisitCoupledDiscrepancy
import ColdStartV13.VisitClockFit

/-! Exact off-physical-tree clock consumer on the real stored controller
configuration, whose speed and radius can differ from physical copies. -/
namespace ColdStartV13.VisitAuxClock

open ColdStartV13.VisitController ColdStartV13.VisitGrid ColdStartV13.VisitCoefficients
open ColdStartV13.VisitScales ColdStartV13.VisitStorageBridge
open ColdStartV13.VisitCoupledDiscrepancy ColdStartV13.VisitClockCancellation
open ColdStartV13.VisitClockFit ColdStartV13.ImplicitRowMap
open ColdStartV13.Quadrature ColdStartV13.QuadratureTensor
open Set
open scoped BigOperators

noncomputable section

variable {p d : ℕ}

def cubeMatrix (q L : ℝ) (cfg : Config p d) : Cube p → Cube p → ℝ :=
  coefficient p cfg.row.radius cfg.row.speed (R q (cfg.row.radius*cfg.row.speed)) L

def cubeWidth (q L : ℝ) (cfg : Config p d) (j : Cube p) : ℝ :=
  cfg.row.radius*scale p (R q (cfg.row.radius*cfg.row.speed)) L j

def cubeRight (q L : ℝ) (cfg : Config p d) (x W G : Vec d) (j : Cube p) : Vec d :=
  let R₀ := R q (cfg.row.radius*cfg.row.speed)
  x+(cfg.row.radius*tAt p R₀ j) • W+(cfg.row.radius*θAt p R₀ L j) • G

structure AuxFrame (q L : ℝ) (cfg : Config p d) where
  force : ℝ → Vec d → Vec d
  lip : NNReal
  rowBound : NNReal
  force_lip : ∀ j, LipschitzWith lip (force (cubeWidth q L cfg j))
  row_bound : ∀ i, ∑ j, |cubeMatrix q L cfg i j| ≤ (rowBound:ℝ)
  contract : lip*rowBound < 1

def centers {q L : ℝ} {cfg : Config p d} (F : AuxFrame q L cfg) (x W G : Vec d) :
    Cube p → Vec d :=
  solve (cubeMatrix q L cfg) (fun j => F.force (cubeWidth q L cfg j))
    F.force_lip F.row_bound F.contract (cubeRight q L cfg x W G)

def forces {q L : ℝ} {cfg : Config p d} (F : AuxFrame q L cfg) (x W G : Vec d) (j : Cube p) :
    Vec d :=
  F.force (cubeWidth q L cfg j) (centers F x W G j)

private theorem sum_list {V : Type*} [AddCommMonoid V] {n : ℕ} (f : Fin n → V) :
    ((List.finRange n).map f).sum = ∑ i, f i := (Fin.sum_univ_def f).symm

private theorem sum_flatMap_map {α β V : Type*} [AddMonoid V]
    (xs : List α) (ys : α → List β) (f : β → V) :
    ((xs.flatMap ys).map f).sum = (xs.map (fun a => ((ys a).map f).sum)).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [List.flatMap_cons,ih]

private theorem allCube_vector_sum (f : Cube p → Vec d) :
    ((allCube p).map f).sum = ∑ j, f j := by
  simp only [allCube,sum_flatMap_map,List.map_map,Function.comp_def,sum_list,
    Cube,Fintype.sum_prod_type]

/-- The comparison center used by the actual stored-row Δ identity is
literally the unique contracted comparison table on that configuration. -/
theorem centers_eq_localComparisonCenter {q L : ℝ} {cfg : Config p d} (F : AuxFrame q L cfg)
    (x W G : Vec d) (j : Cube p) :
    centers F x W G j = localComparisonCenter q L cfg x W G (forces F x W G) j := by
  have he := congrFun (solve_eq (cubeMatrix q L cfg) (fun k => F.force (cubeWidth q L cfg k))
    F.force_lip F.row_bound F.contract (cubeRight q L cfg x W G)) j
  unfold localComparisonCenter localNewCorrection
  rw [allCube_vector_sum]
  exact he

theorem aux_zero_force {q L : ℝ} {cfg : Config p d} (hp : 1≤p) (F : AuxFrame q L cfg)
    (x W G : Vec d) (i : Clock p) :
    forces F x W G (startIndex i) = F.force cfg.row.radius x := by
  obtain ⟨ht,hz,hs⟩ := start_geometry hp (R q (cfg.row.radius*cfg.row.speed)) L i
  have hc := centers_eq_localComparisonCenter F x W G (startIndex i)
  unfold localComparisonCenter localNewCorrection at hc
  simp [ht,hz,coefficient] at hc
  simp only [forces,cubeWidth,hs,mul_one,hc]

theorem actual_aux_error_of_exact_gain {q L : ℝ} {cfg : Config p d} {M k n : ℕ}
    (hp : 1≤p) (hM : M≤(2^p)^2+1) (hFreq : 2*(k+4)≤M)
    (F : AuxFrame q L cfg) (grad : Vec d → Vec d) (noise : Noise p d)
    (hAux : cfg.task=.auxiliary) (hδ : 0<cfg.row.speed) (x W : Vec d)
    (Gstar : ℝ → Vec d) (hG : Gstar 0=readGain noise cfg)
    (C' : Clock p → Vec d) {f : ℝ → Vec d} {B Dout Dchild : ℝ}
    (hB : 0≤B) (cert : SliceCertificate k f B)
    (hd : ∀ u ∈ Icc (0:ℝ) 1,
      HasDerivAt Gstar (cfg.row.speed • (F.force cfg.row.radius x-f u)) u)
    (hOut : ∀ i : Clock p,
      ‖forces F x W (Gstar 0) (outIndex i)-f (node ((2^p)^2) i)‖≤Dout)
    (hChild : ∀ i : Clock p, ‖outputReturns q L grad noise n cfg i-C' i‖≤Dchild) :
    let Q := forces F x W (Gstar 0)
    ‖(visit q L grad noise (n+1) cfg).value-
      idealAuxReturn (outputWeight p) cfg.row.speed (Gstar 1) (F.force cfg.row.radius x)
        C' (fun i => Q (outIndex i))‖ ≤
      Dchild+(Dout+(1+valueNorm ((2^p)^2))*baseError M k B) := by
  intro Q
  let δ := cfg.row.speed
  have hZero (i : Clock p) : Q (startIndex i)=F.force cfg.row.radius x :=
    aux_zero_force hp F x W (Gstar 0) i
  have hf := clock_fit_of_exact_gain hp hM hFreq Gstar (F.force cfg.row.radius x) δ Q
    hZero hB cert hd hOut
  rw [fitted_clock_endpoint hp δ (Gstar 0) (F.force cfg.row.radius x) Q hZero,hG] at hf
  change ‖approxClock (outputWeight p) δ (readGain noise cfg) (F.force cfg.row.radius x)
    (fun i => Q (outIndex i))-Gstar 1‖ ≤ |δ| * _ at hf
  have hΔ := actual_aux_discrepancy q L grad noise n cfg hAux hδ.ne'
    (Gstar 1) (F.force cfg.row.radius x) C' (fun i => Q (outIndex i))
  dsimp only at hΔ
  rw [hΔ]
  have hw : ∑ i : Clock p, outputWeight p i = 1 := by
    unfold outputWeight
    rw [Fin.sum_univ_eq_sum_range]
    change ∑ i ∈ Finset.range ((2^p)^2+1), clenshawCurtis (gridN p) i = 1
    rw [← order_gridN p hp]
    exact weight_mass_one _ _
  have hn i : 0 ≤ outputWeight p i := (clenshawCurtis_bounds _ _).1.le
  refine (norm_sub_le _ _).trans (add_le_add
    (ForceTree.norm_mean_le (outputWeight p) hn hw _ hChild) ?_)
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hδ.le)]
  refine (mul_le_mul_of_nonneg_left hf (inv_nonneg.mpr hδ.le)).trans_eq ?_
  rw [abs_of_pos hδ,← mul_assoc,inv_mul_cancel₀ hδ.ne',one_mul]

end
end ColdStartV13.VisitAuxClock
