import ColdStartV13.VisitFullArithmeticCore

/-!
# Counted decoder acquisition and final rescaling

The decoder root is independent of the momentum projection. Its one
physical path uses independent Gaussian vectors in order. All auxiliary
subtrees still draw the independent noises indicated by their visit.
-/

namespace ColdStartV13.VisitDecoderArithmeticCore

open VisitArithmetic VisitController VisitPackedScope VisitRoutingArithmetic
open VisitVectorArithmetic VisitOuterArithmetic VisitProjectionWeights VisitProjectionCache
open VisitCacheController VisitCacheVisitBudget VisitCachedTraversalBudget
open VisitTableArithmetic VisitTraversalSetup VisitGrid VisitDenseArithmetic
open VisitChargedTraversal VisitChargeBounds VisitScales Precision

noncomputable section

def decoderPaths {p : ℕ} (path : List (Edge p)) : ℕ → List (List (Edge p))
  | 0 => []
  | k+1 => path :: decoderPaths (.output 0::path) k

def initialDecoderPaths (p k : ℕ) : List (List (Edge p)) :=
  decoderPaths [.root (firstRoot p).val] k

theorem decoderPaths_length {p : ℕ} (path : List (Edge p)) (k : ℕ) :
    (decoderPaths path k).length = k := by
  induction k generalizing path with
  | zero => rfl
  | succ k ih => simp [decoderPaths, ih]

def decoderCacheRun (p k : ℕ) {d : ℕ} (base : List (Vec d)) : Exec (Cache p d) :=
  (mapRun (loadVector .gaussian) base).thenDo fun ys =>
    Exec.pure ((initialDecoderPaths p k).zip ys)

theorem decoderCacheRun_exact (p k : ℕ) {d : ℕ} (base : List (Vec d)) :
    (decoderCacheRun p k base).value = (initialDecoderPaths p k).zip base := by
  simp [decoderCacheRun, Exec.thenDo, Exec.pure, mapRun_exact, loadVector_exact]

theorem decoderCacheRun_count (p k : ℕ) {d : ℕ} (base : List (Vec d)) :
    (decoderCacheRun p k base).tape.length ≤ base.length*d := by
  simp only [decoderCacheRun, Exec.thenDo, Exec.pure, List.append_nil]
  exact mapRun_cost_le _ _ _ (fun x _ => loadVector_count _ x)

theorem decoderCacheRun_size (p k : ℕ) {d : ℕ} (base : List (Vec d)) :
    (decoderCacheRun p k base).value.length ≤ k := by
  simp [decoderCacheRun_exact, initialDecoderPaths, decoderPaths_length]

def cacheDecoderRun {p d : ℕ} (q L : ℝ) (k : ℕ) (X Z : Vec d)
    (gradient : Vec d → Vec d) (entries : Cache p d) (fresh : Noise p d) : Exec (Result d) :=
  (rootSetupRun p X Z).thenDo fun block =>
    (varianceRun p k).thenDo fun var =>
      (rootReadRun block .decode (firstRoot p)).thenDo fun cfg =>
        cacheVisitRun q L (readCell var) gradient entries fresh k cfg

theorem cacheDecoderRun_exact {p d : ℕ} (hp : 1 ≤ p) (q L : ℝ) (k : ℕ) (X Z : Vec d)
    (gradient : Vec d → Vec d) (entries : Cache p d) (fresh : Noise p d) :
    (cacheDecoderRun q L k X Z gradient entries fresh).value =
      decodeTraverse q L k X Z gradient (cacheNoise entries fresh) := by
  have hv a (ha : a < k) := varianceRun_exact hp ha
  simp only [cacheDecoderRun, Exec.thenDo, rootSetupRun_exact p hp, rootReadRun_exact, decodeTraverse]
  rw [cacheVisitRun_exact hp q L (readCell (varianceRun p k).value) gradient entries fresh k hv,
    packedRoot_abstract]

private theorem weightLevels_nonempty {p : ℕ} (ls : List (Clock p × ℝ)) (xs : List (WeightedPath p))
    (hl : 1 ≤ ls.length) (hx : 1 ≤ xs.length) (k : ℕ) :
    k ≤ (weightLevels ls k xs).length := by
  induction k generalizing xs with
  | zero => simp
  | succ k ih =>
    have hc : 1 ≤ (nextLevel ls xs).length := by rw [nextLevel_length]; exact Nat.mul_pos hx hl
    have hh := ih _ hc
    rw [weightLevels, List.length_append]
    omega

theorem physicalWeights_depth_le {p : ℕ} (hp : 1 ≤ p) (H : ℕ) :
    H-1 ≤ (physicalWeights p H).length := by
  unfold physicalWeights
  apply weightLevels_nonempty
  · simp [localWeights]
  · have hi := firstRoot_interior hp
    have hmem : firstRoot p ∈ rootIndices p := by
      simp only [rootIndices, List.mem_filter, List.mem_finRange, decide_eq_true_eq, true_and]
      exact hi
    have hh : ((fun i : Clock p => ([.root i.val], Quadrature.fejer (gridN p) i) :
        Clock p → WeightedPath p) (firstRoot p)) ∈ rootWeights p := List.mem_map_of_mem hmem
    exact Nat.pos_of_ne_zero (fun h => List.not_mem_nil (List.length_eq_zero_iff.mp h ▸ hh))

def decoderCoreRun {p d : ℕ} (q L a LU ε₀ : ℝ) (k : ℕ) (X Z xstar : Vec d)
    (gradient : Vec d → Vec d) (base : List (Vec d)) (fresh : Noise p d) (Gend : Vec d) :
    Exec (Vec d × Call) :=
  (loadVector .gaussian Z).thenDo fun z =>
    (decoderCacheRun p k base).thenDo fun table =>
      (cacheDecoderRun q L k X z gradient table fresh).thenDo fun R =>
        (decodeScaleRun xstar (R.output.getD 0) Gend a LU ε₀).thenDo fun y => Exec.pure (y,R.trace)

theorem decoderCoreRun_exact {p d : ℕ} (hp : 1 ≤ p) (q L a LU ε₀ : ℝ) (k : ℕ) (X Z xstar : Vec d)
    (gradient : Vec d → Vec d) (base : List (Vec d)) (fresh : Noise p d) (Gend : Vec d) :
    (decoderCoreRun q L a LU ε₀ k X Z xstar gradient base fresh Gend).value =
      (let t := (initialDecoderPaths p k).zip base
       let R := decodeTraverse q L k X Z gradient (cacheNoise t fresh)
       (xstar + Real.sqrt (a/LU) • (R.output.getD 0+ε₀ • Gend),R.trace)) := by
  simp only [decoderCoreRun, Exec.thenDo, Exec.pure, loadVector_exact, decoderCacheRun_exact,
    cacheDecoderRun_exact hp, decodeScaleRun_exact]

theorem decoderCoreRun_has_stop {p d : ℕ} (hp : 1 ≤ p) (q L : ℝ) (k : ℕ) (X Z : Vec d)
    (gradient : Vec d → Vec d) (entries : Cache p d) (fresh : Noise p d) :
    ∃ y, (cacheDecoderRun q L k X Z gradient entries fresh).value.output = some y := by
  rw [cacheDecoderRun_exact hp]
  exact decodeTraverse_output _ _ _ _ _ _ _

private theorem sizeAux {p : ℕ} (hp : 4 ≤ p) :
    let M := (2^p:ℕ)
    let m := M^4
    4096 ≤ m ∧ M^2 ≤ m ∧ p ≤ m ∧ gridN p ≤ m ∧ M^2+1 ≤ 2*m := by
  dsimp only
  have hM : 16 ≤ (2^p:ℕ) := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hp
  have hBig : 4096 ≤ ((2^p)^4:ℕ) :=
    (show 4096 ≤ 16^4 by decide).trans (Nat.pow_le_pow_left hM 4)
  have h1 : (2^p)^2 ≤ ((2^p)^4:ℕ) :=
    Nat.pow_le_pow_right (by omega) (by decide)
  have h2 : p ≤ (2^p:ℕ) := by
    clear hp hBig h1 hM
    induction p with
    | zero => simp
    | succ b ih =>
      have hu : 0 < (2^b:ℕ) := by positivity
      rw [pow_succ]
      omega
  have h3 : p ≤ ((2^p)^4:ℕ) := h2.trans (Nat.le_self_pow (by decide) _)
  have h4 : gridN p ≤ ((2^p)^4:ℕ) :=
    (Nat.sub_le ..).trans ((Nat.div_le_self ..).trans h1)
  exact ⟨hBig,h1,h3,h4,by omega⟩

/-- An explicit polynomial bound that includes the endpoint additions to the rule. -/
private theorem ruleAux {p i : ℕ} (hp : 4 ≤ p) (hi : i ≤ (2^p)^2) :
    6*p+gridN p*(6*gridN p*i+7)+i+11 ≤ 32*(((2^p)^4:ℕ)^3) := by
  let m := (((2^p)^4):ℕ)
  obtain ⟨hm,hm2,hp',hg, _⟩ := sizeAux hp
  have hi' : i ≤ m := hi.trans hm2
  have hm1 : 1 ≤ m := by omega
  have hm12 : m ≤ m^2 := Nat.le_self_pow (by decide) _
  have hm23 : m^2 ≤ m^3 := Nat.pow_le_pow_right hm1 (by decide)
  have ha : 6*gridN p*i ≤ 6*m^2 :=
    (Nat.mul_le_mul (Nat.mul_le_mul_left 6 hg) hi').trans_eq (by ring)
  have hb : 6*gridN p*i+7 ≤ 13*m^2 := by omega
  have hc : gridN p*(6*gridN p*i+7) ≤ 13*m^3 :=
    (Nat.mul_le_mul hg hb).trans_eq (by ring)
  change _ ≤ 32*m^3
  have hp'' : p ≤ m := hp'
  omega

private theorem setupAux {d n M p H : ℕ} (hd : 1 ≤ d) (hN : 4096 ≤ n) (hM : M^2 ≤ n)
    (hp : p ≤ n) (hH : H ≤ n) :
    (n^4 + (M^2+1)*(6*p+3*M^2+6+2*d)) +
      ((M^2+1)*(32*n^3)+2*H^2) +
      3*(M^2+1) + (M^2+1)*(32*n^3+6*(M^2+1)) + 2*d*(M^2+1) ≤ d*n^8 := by
  let c := M^2+1
  have hn : 1 ≤ n := by omega
  have hn2 : n ≤ n^2 := Nat.le_self_pow (by decide) _
  have hn3 : n^2 ≤ n^3 := Nat.pow_le_pow_right hn (by decide)
  have hn4 : n^3 ≤ n^4 := Nat.pow_le_pow_right hn (by decide)
  have hcap : c ≤ 2*n := by unfold c; omega
  have hR : 6*p+3*M^2+6+2*d ≤ 17*d*n := by
    have h1 := Nat.le_mul_of_pos_left n hd
    have h2 := Nat.le_mul_of_pos_right d hn
    have h3 : 1 ≤ d*n := hn.trans h1
    rw [Nat.mul_assoc]
    omega
  have ha : c*(6*p+3*M^2+6+2*d) ≤ 34*d*n^2 :=
    (Nat.mul_le_mul hcap hR).trans_eq (by ring)
  rw [Nat.mul_assoc] at ha
  have hb : c*(32*n^3) ≤ 64*n^4 :=
    (Nat.mul_le_mul_right _ hcap).trans_eq (by ring)
  have hc : 2*H^2 ≤ 2*n^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hH _)
  have hF : 32*n^3+6*c ≤ 44*n^3 := by omega
  have he : c*(32*n^3+6*c) ≤ 88*n^4 :=
    (Nat.mul_le_mul hcap hF).trans_eq (by ring)
  have hh : 2*d*c ≤ 4*d*n :=
    (Nat.mul_le_mul_left _ hcap).trans_eq (by ring)
  rw [show 4*d*n = 4*(d*n) by ring] at hh
  have hbase : 1 ≤ n^4 := Nat.one_le_pow _ _ hn
  have hz : n^4 ≤ d*n^4 := Nat.le_mul_of_pos_left _ hd
  have hz2 : d*n^2 ≤ d*n^4 := Nat.mul_le_mul_left _ (hn3.trans hn4)
  have hz1 : d*n ≤ d*n^4 := Nat.mul_le_mul_left _ (hn2.trans (hn3.trans hn4))
  have hdn : d*n^4 ≤ d*n^7 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (by decide))
  have hd8 : 256*(d*n^7) ≤ d*n^8 := calc
    _ = (d*n^7)*256 := Nat.mul_comm _ _
    _ ≤ (d*n^7)*n := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring
  change (n^4+c*(6*p+3*M^2+6+2*d))+(c*(32*n^3)+2*H^2)+
    3*c+c*(32*n^3+6*c)+2*d*c ≤ _
  omega

private theorem depthAux {A K s : ℕ} (hA : 90 ≤ A) (hK : 16 ≤ K) (hdy : K = 2^s) :
    4 ≤ s*A ∧ (n A K) = ((2^(s*A))^4:ℕ) ∧ K/2-1 ≤ n A K := by
  have hp : 4 ≤ s*A := (exponent_ge_four hK hdy).trans (Nat.le_mul_of_pos_right _ (by omega))
  have hn : n A K = ((2^(s*A))^4:ℕ) := by
    change (M₀ A K)^4 = _
    rw [M₀_dyadic hdy]
  have hk : K ≤ n A K := (Nat.le_self_pow (by omega : A ≠ 0) K).trans (Nat.le_self_pow (by decide) _)
  exact ⟨hp,hn,(show K/2-1 ≤ K by omega).trans hk⟩

private theorem traversalSetupAux {p d k : ℕ} (hp : 4 ≤ p) (hd : 1 ≤ d)
    (hk : k ≤ ((2^p)^4:ℕ)) (X Z : Vec d) :
    let M := (2^p:ℕ)
    let m := M^4
    let c := M^2+1
    (rootSetupRun p X Z).tape.length + (varianceRun p k).tape.length +
      3*c+c*(32*m^3+6*c)+2*d*c ≤ d*m^8 := by
  dsimp only
  obtain ⟨hm,hm2,hp', _, _⟩ := sizeAux hp
  have hv := varianceRun_count_le p k
  have hv' := Nat.mul_le_mul_left (((2^p)^2:ℕ)+1) (ruleAux hp (le_refl ((2^p)^2)))
  have h := setupAux hd hm hm2 hp' hk
  exact (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add (rootSetupRun_count_le p hp X Z)
      (hv.trans (Nat.add_le_add_right hv' _))) _) _) _).trans h


private theorem cacheRootVisitCount {A K s d : ℕ} (hA : 90 ≤ A) (hK : 16 ≤ K)
    (hdy : K = 2^s) (hcut : A^2 ≤ K) (hd : 1 ≤ d) (hp : 1 ≤ s*A)
    (gradient : Vec d → Vec d) (entries : Cache (s*A) d) (fresh : Noise (s*A) d)
    (X Z : Vec d) (i : Clock (s*A)) :
    (cacheVisitRun (q A K) (bits A K s) (readCell (varianceRun (s*A) (K/2-1)).value)
      gradient entries fresh (K/2-1) (rootReadRun (rootSetupRun (s*A) X Z).value .decode i).value).tape.length ≤
      (d*n A K^7+(1+entries.length*(10*(K/2)+1)))*VisitCost.fan (2^(s*A)) (K/2)^(K/2-1) := by
  rw [rootSetupRun_exact _ hp, rootReadRun_exact]
  apply cacheVisitRun_live_count hA hK hdy hcut hd _ gradient entries fresh (K/2-1) 0
  · rw [packedRoot_abstract]
    exact .root .decode X Z i
  · exact packedRoot_sized _ _ _ _
  · omega
  · rfl
  · exact fun _ hi => varianceRun_exact hp hi

theorem cacheDecoderRun_count {A K s d : ℕ} (hA : 90 ≤ A) (hK : 16 ≤ K)
    (hdy : K = 2^s) (hcut : A^2 ≤ K) (hd : 1 ≤ d) (X Z : Vec d) (gradient : Vec d → Vec d)
    (entries : Cache (s*A) d) (fresh : Noise (s*A) d)
    (he : entries.length ≤ (physicalWeights (s*A) (K/2)).length) :
    (cacheDecoderRun (q A K) (bits A K s) (K/2-1) X Z gradient entries fresh).tape.length ≤ d*n A K^K := by
  obtain ⟨hp,hn,hk⟩ := depthAux hA hK hdy
  have hp' : 1 ≤ s*A := by omega
  let p := s*A
  let k := K/2-1
  let M := (2^p:ℕ)
  let m := n A K
  let c := M^2+1
  let f := VisitCost.fan M (K/2)
  let b := d*m^7+(1+entries.length*(10*(K/2)+1))
  let W := 32*m^3
  let block : Exec (PackedTable p d) := rootSetupRun p X Z
  let var := varianceRun p k
  have hblock : block.value.length ≤ c := by
    rw [rootSetupRun_exact p hp']
    simp [rootBlock, c, M]
  have hread : (rootReadRun block.value .decode (firstRoot p)).tape.length ≤ 6*c :=
    (rootReadRun_count _ _ _).trans (Nat.mul_le_mul_left _ hblock)
  have hpre : block.tape.length+var.tape.length+3*c+c*(W+6*c)+2*d*c ≤ d*m^8 := by
    unfold W m
    rw [hn]
    exact traversalSetupAux hp hd (hn ▸ hk) X Z
  have hc : 1 ≤ c := by unfold c; omega
  have h1 : 6*c ≤ c*(W+6*c) :=
    (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_left _ hc)
  have hpre' : block.tape.length+var.tape.length+6*c ≤ d*m^8 := by omega
  have hf : 0 < f := by unfold f VisitCost.fan; omega
  have hdepth : k ≤ K/2 := by unfold k; omega
  have hVisit := (cacheRootVisitCount hA hK hdy hcut hd hp' gradient entries fresh X Z
    (firstRoot p)).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hf hdepth))
  simp only [cacheDecoderRun, Exec.thenDo, List.length_append]
  have hbudget := cachedTraversalBudget hA hK hdy hcut hd _ he
  change block.tape.length+(var.tape.length+((rootReadRun block.value .decode
    (firstRoot p)).tape.length+_)) ≤ _
  have htot := (Nat.add_le_add_left (Nat.add_le_add_left
    (Nat.add_le_add hread hVisit) var.tape.length) block.tape.length)
  exact htot.trans ((show block.tape.length+(var.tape.length+(6*c+b*f^(K/2))) ≤
    d*m^8+b*f^(K/2) from by rw [← add_assoc, ← add_assoc]; exact Nat.add_le_add_right hpre' _).trans hbudget)



theorem decoderCoreRun_count {A K s d : ℕ} (hA : 90 ≤ A) (hK : 16 ≤ K)
    (hdy : K = 2^s) (hcut : A^2 ≤ K) (hd : 1 ≤ d) (a LU ε₀ : ℝ) (X Z xstar : Vec d)
    (gradient : Vec d → Vec d) (base : List (Vec d)) (hbase : base.length = K/2-1)
    (fresh : Noise (s*A) d) (Gend : Vec d) :
    (decoderCoreRun (q A K) (bits A K s) a LU ε₀ (K/2-1) X Z xstar gradient base fresh Gend).tape.length ≤
      3*d*n A K^K := by
  obtain ⟨hp,_,hk⟩ := depthAux hA hK hdy
  have hp' : 1 ≤ s*A := by omega
  let p := s*A
  let G := decoderCacheRun p (K/2-1) base
  let R := cacheDecoderRun (q A K) (bits A K s) (K/2-1) X Z gradient G.value fresh
  have hsize := (decoderCacheRun_size p (K/2-1) base).trans (physicalWeights_depth_le hp' (K/2))
  have hG := decoderCacheRun_count p (K/2-1) base
  have hR : R.tape.length ≤ d*n A K^K := cacheDecoderRun_count hA hK hdy hcut hd X Z gradient _ fresh hsize
  have hload := loadVector_count .gaussian Z
  have hscale := decodeScaleRun_count xstar (R.value.output.getD 0) Gend a LU ε₀
  have hn : 16 ≤ n A K := hK.trans ((Nat.le_self_pow (by omega : A ≠ 0) K).trans
    (Nat.le_self_pow (by decide) _))
  have hKn : n A K ≤ n A K^K := Nat.le_self_pow (by omega) _
  have hG' : G.tape.length ≤ d*n A K^K :=
    hG.trans ((Nat.mul_le_mul_right _ ((hbase ▸ hk).trans hKn)).trans_eq (by ring))
  have hdN := Nat.mul_le_mul_left d (hn.trans hKn)
  simp only [decoderCoreRun, Exec.thenDo, Exec.pure, List.length_append, List.append_nil, loadVector_exact]
  change (loadVector .gaussian Z).tape.length+(G.tape.length+(R.tape.length+
    (decodeScaleRun xstar (R.value.output.getD 0) Gend a LU ε₀).tape.length)) ≤ _
  rw [Nat.mul_assoc]
  omega

end
end ColdStartV13.VisitDecoderArithmeticCore
