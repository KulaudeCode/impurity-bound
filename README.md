# impurity-bound — Lean 4 による形式検証

論文 **"Bulk Entanglement Bounds Quantum Impurity Entropy from Below"**(Y. Kusuki)の
Lean 4 + Mathlib による形式化です。

主定理(論文の式 (3)):任意の温度 `T > 0` と交差比 `0 < x < 1` に対して

```
s_B(T) ≥ −I⁽³⁾(1/2) − c ≥ −I⁽³⁾(x) − c + (2c/9) log(2x)
```

```lean
theorem ImpurityBound.main_theorem {𝒞 : BulkCFT} (F : BoundaryFlow 𝒞) (W : TwistData 𝒞)
    {T x : ℝ} (hT : 0 < T) (hx0 : 0 < x) (hx1 : x < 1) :
    -𝒞.I3 - 𝒞.c ≤ F.sB T ∧
    -W.I3fun x - 𝒞.c + 2 * 𝒞.c / 9 * Real.log (2 * x) ≤ -𝒞.I3 - 𝒞.c
```

## この定理が保証すること・しないこと(重要)

これは物理の論文です。場の量子論からの入力(開閉双対性、熱的 g 定理、量子エネルギー不等式、
レプリカ面の縫い合わせ評価など)は Mathlib から導出できないため、**Lean の `axiom` としてではなく、
構造体のフィールド(=定理の仮定)として明示**しています(`ImpurityBound/Core/Setup.lean`)。

* **証明されていること**:それらの仮定から論文の主要な結論(式 (1)–(22)、`C_B → 0`、
  Discussion 節の 2 つの主張)に至る演繹、および論文中の純粋数学(S1 節のテータ関数、
  S4 節の幾何と数値評価、S2・S5 節の解析、S6 節の組合せ論と指標公式など)。
  `sorry`・独自公理・`native_decide` は一切なく、全宣言が Lean 標準の 3 公理
  (`propext`, `Classical.choice`, `Quot.sound`)だけに依存します。
  証明も仮定もしていない記述は、下の「形式化していない記述」に列挙しています。
* **仮定されていること**:下の「信頼境界」の表にある物理的入力。これらの正しさ自体
  (たとえば S3 節の Koebe 反復による一様化、S4 節の Dirichlet エネルギーの単調性、
  S7 の熱核評価)は形式化の対象外です。
* **`I3` は実数のパラメータです**:`𝒞.I3` を制約しているのは、振幅 `P` のノルム上界 `P_bound`
  (と `TwistData` の条件)だけです。したがって `main_theorem` が Lean の中で文字どおり述べて
  いるのは「`P_vac` と鏡映正値性を満たす振幅 `P` のノルムが `e^N` 以下なら `s_B ≥ −N − c`」です。
  その `N` として Rényi 相互情報量 `I⁽³⁾(1/2)` が取れること(論文の式 (13)・(14) と S3・S4 節)は
  物理的入力であり、構造体はそれを強制しません。式 (2) の Rényi エントロピーの定義は Lean 上で
  `𝒞.I3` と結び付いていません。同様に `P`・`U`・`Θ` も、仮定を満たす任意のデータです。
* **仮定の無矛盾性(モデル)**:仮定の構造体を実際に満たす例を 2 つ構成しています。
  * `c = 0`(`Model/Trivial.lean`):自明なバルク理論と、切り離された有限準位の不純物。
    ただし `c = 0` では仮定そのものから閉チャネル状態が真空に比例することが従うため
    (`BoundaryFlow.ψt_eq_vac_of_c_eq_zero`)、このモデルは必然的に退化しています。
  * `c = 1`(`Model/FreeBoson.lean`。双対性は `Model/FreeBosonModular.lean`、Hilbert 空間の
    構成は `Model/FreeBosonHilbert.lean`):`c = 1` の指標 `θ₃/η` の S 不変性
    (`Model.FreeBoson.open_closed_duality`)を開閉双対性として用い、閉チャネル状態が励起成分を
    もつ(`⟨D⟩ > 0`、`a₀ < 1`)例。`Model.exists_model_c_one`、
    `Model.exists_model_c_one_nondegenerate`。このモデルは `z_B ≡ 1`、`s_B(T) ≡ 0` の共形境界で、
    温度依存性は自明です(`Model.addImpurity` を適用すると、温度依存する `c = 1` の例が
    得られます)。**このモデルの `P`・`U`・`Θ`・`I3` は仮定を満たす
    ように構成した数学的な例であり、実際の自由ボソン CFT の縫い合わせ振幅・Möbius ユニタリ・
    相互情報量ではありません**(コンパクトボソンの半径や境界条件も特定していません)。
    示しているのは「仮定が `c = 1` で互いに矛盾しない」ことだけで、「実際の CFT が仮定を満たす」
    ことではありません。`c = 1/2` や `c = N/2`(Ising、対称オービフォールド)のモデルは
    ありません。

## 検証の実行方法

```bash
lake exe cache get                      # Mathlib のビルドキャッシュを取得
lake build                              # ライブラリ全体をビルド
lake env lean scripts/AxiomAudit.lean   # 全宣言の公理監査 + インポート漏れの検査
./scripts/kernel-replay.sh              # 全モジュールのカーネル再検証(leanchecker)
```

* `scripts/AxiomAudit.lean` は `ImpurityBound.*` モジュールで定義された**すべての宣言**の依存関係を
  たどり、標準 3 公理以外(`sorryAx` や `native_decide` 由来の公理を含む)が 1 つでもあれば
  失敗します。また、`ImpurityBound/` 以下にルートモジュールからインポートされていない `.lean`
  ファイル(=ビルドも監査もされないファイル)があれば失敗します。
* 公理監査はカーネルによる型検査の代わりではありません。型検査は `lake build` が行い、
  `scripts/kernel-replay.sh` が `leanchecker` で `ImpurityBound/` 以下の各モジュールの宣言を
  独立にカーネルで再検証します。再検証はモジュールを 1 つずつ順に実行します。Lean v4.36.0 の
  `leanchecker` は、指定した名前を接頭辞にもつモジュールの `.olean` をすべて対象にし、1 回の
  呼び出しで複数のモジュールを再検証するとセグメンテーション違反で異常終了するためです
  (Mathlib 自身のモジュールでも同じ現象が起きます)。このため、スクリプトは再検証の前に、
  対応するソースファイルのないビルド成果物(リネーム・削除されたモジュールの残骸)を削除します。
  また、ルートモジュール `ImpurityBound.lean`(import のみで宣言を含まず、再検証の対象外)を除いて、
  あるモジュール名が別のモジュール名の接頭辞になる配置(`X.lean` と同名ディレクトリ `X/`)を
  避けています。

GitHub Actions(`.github/workflows/lean.yml`)でも同じビルド・監査・再検証を実行します。

環境:Lean `v4.36.0`、Mathlib `v4.36.0`。

## 信頼境界:物理的入力

主定理と低温の結果の入力(`Core/Setup.lean` の構造体のフィールド):

| 入力(論文) | Lean での形 |
|---|---|
| コンパクト・ユニタリ CFT、真空の一意性、バルクギャップ `Δ₁ > 0` | `BulkCFT.c`, `ι`, `H`, `basis`, `Δ`, `vac`, `Δ_vac`, `gap`, `gap_pos`, `gap_le`, `c_nonneg` |
| 式 (13)・(14)+S3・S4 節:3 穴球面の振幅のノルムが `exp I⁽³⁾(1/2)` 以下 | `BulkCFT.I3`(実数パラメータ), `P`, `P_bound` |
| 真空で埋めた円環の転送作用素 `P(Ω,v) = e^{-πD/3} U e^{-ℓD} v`(S4 節) | `BulkCFT.U`, `U_vac`, `P_vac`(`ℓ = Geometry.ellStar`) |
| 反線形な鏡映 `Θ` | `BulkCFT.Θ`, `Θ_vac` |
| 閉チャネル状態 `e^{-πuD}|B_β⟩` と半群則 | `BoundaryFlow.ψt`, `ψt_semigroup` |
| 開チャネルの離散スペクトルと有限な Gibbs トレース | `BoundaryFlow.κ`, `E`, `κ_nonempty`, `summable_gibbs` |
| 式 (6):開閉双対性 | `BoundaryFlow.open_closed` |
| 熱的 g 定理(`F_B` は凹)、`z_B` の微分可能性 [4,5] | `BoundaryFlow.g_theorem`, `zB_differentiable` |
| 式 (11):カイラル量子エネルギー不等式、`p = ⟨T_ξξ⟩ + ⟨T_ηη⟩` | `BoundaryFlow.qei` |
| 鏡映正値性:`(v,w) ↦ ⟨ψ_u|P(Θv,w)⟩` が半正定値 | `BoundaryFlow.rp` |
| 式 (S2):Möbius 共変性 `⟨D⟩_{U†ψ_u} = λ⟨D⟩_{ψ_u}`(`λ = Geometry.lamStar`) | `BoundaryFlow.mobius` |
| `e^{2I⁽³⁾(x)}` の正係数展開、ツイスト場 4 点関数の交差対称性、`I⁽³⁾(1/2)` との整合 | `TwistData.I3fun`, `σ`, `coeff`, `expo`, `coeff_nonneg`, `expansion`, `crossing`, `I3fun_half` |

個別の定理の仮定として入る入力:

| 入力(論文) | Lean での形 |
|---|---|
| 式 (20) [15]:対称オービフォールドは `c = N/2`(1 コピーは `c₁ = 1/2`)で、縮退度 `g_seed^N dim R/√N!`(自由境界・自明表現で `1/√N!`、`s_UV = −½ log N!`)の境界をもつ | 定義 `Orbifold.orbifoldDegeneracy`(`sUV_eq` は計算のみ);`Orbifold/Link.lean` の定理の仮定 `hc`, `hc1`;`I3fun_ge_of_conformal` の仮定 `hg`、`I3fun_ge_of_flow` の仮定 `hUV`(`s_B(T) ≤ −½ log N!` となる流れの存在) |
| (S6) のレプリカ公式、(S7) の一様評価 `Z_Ising(Y_φ) ≤ e^{O(N)}`、Weyl 項 | `Orbifold.I3_le_of_S6`, `I2_le_of_S6` の仮定 `hS6`, `hZ`, `hW`, `hpos`(被覆の分配関数の和が正)。その結論(式 (21) の上界)は `entropy_loss_le_of_flow`, `eq22_of_singlet_projection` に仮定 `hI3` として渡します |
| Ref. [15]:自明表現の境界ではストリップのトレースが置換一重項への射影になる | `Orbifold.eq22_of_singlet_projection`, `zB_orbifold`, `sB_orbifold` などの仮定 `hZ` |
| Ref. [1]:Ising 1 コピーの流れは自由境界(`g_seed = 1`、`T → ∞` で `s_h(T) → 0`)から始まり、固定境界(`s_h(0) = −½ log 2`)で終わる | 紫外端:`Orbifold.sUV_of_singlet_projection`, `sB_le_sUV_of_singlet_projection`, `tendsto_entropy_loss_of_singlet_projection` の仮定 `hUV`;赤外端:`eq22_of_singlet_projection`, `s0_of_singlet_projection` などの仮定 `hIR` |
| Ref. [17]:折り畳みで `c` と `I⁽³⁾(1/2)` が 2 倍になり、清浄な導線は単位縮退度の境界になる | `BoundaryFlow.folded_wire_bound` の仮定 `hc`, `hI`, `hclean` |
| 積理論で `c` と `I⁽³⁾(1/2)` が加法的 | `BoundaryFlow.product_theory_bound` の仮定 |
| コンパクトボソンのレプリカ公式 (S1)、`g_N`, `g_D`(式 (5)) | `CompactBoson/Theta.lean` の定義 `I3`, `gN`, `gD` |
| ツイスト場の次元 `(c/12)(n − 1/n)` | 定義 `twistFieldDim` |

幾何定数 `ℓ`, `λ` は仮定ではなく**定義**であり、それが S4 節の幾何量そのものであること
(3 円板の Möbius 標準形、反転距離、式 (S3) の存在と一意性)は `Geometry/Assembly.lean` の
`geometry_summary` で証明されています。

## 論文との対応

### 本文

| 論文 | Lean の定理 | ファイル |
|---|---|---|
| 式 (1) `s_B = ½ lim[S_BB − (πc/3)LT]` | `BoundaryFlow.eq1` | `Core/LowTemperature.lean` |
| 式 (2), (13)(スカラーの恒等式)、交差比 1/2 の配置 | `renyiEntropy`, `trace_ratio_eq_exp_two_mutualInfo`, `crossRatio …` | `Analysis/LogConvex.lean` |
| **式 (3) 第 1 行** | `BoundaryFlow.main_bound` | `Core/MainBound.lean` |
| **式 (3) 第 2 行** | `TwistData.main_bound_cross_ratio`, `TwistData.tangent_bound` | `Core/MainBound.lean` |
| **式 (3) 全体** | `main_theorem` | `Core/MainBound.lean` |
| 共形境界 `g_B ≥ exp[−I⁽³⁾(1/2) − c]`(境界エネルギーのシフトつきも) | `BoundaryFlow.conformal_boundary_bound`, `conformal_boundary_bound_shift` | `Core/MainBound.lean`, `Core/Complements.lean` |
| 残留エントロピーの存在と有限性 | `BoundaryFlow.tendsto_sB`, `s0_ge` | `Core/LowTemperature.lean` |
| 式 (4) | `BoundaryFlow.eq4` | `Core/LowTemperature.lean` |
| 「クロスオーバーの無限列」の注意 | `BoundaryFlow.crossover_losses` | `Core/LowTemperature.lean` |
| 「同じバルク理論でも損失はいくらでも大きくなりうる」 | `Model.entropy_loss_unbounded_of_flow`, `Model.addImpurity`, `Model.sB_addImpurity` | `Model/AddImpurity.lean` |
| 式 (5)、コンパクトボソンの議論(係数 ≥ 1/2、補正 ≥ (log 2)/36 など) | `gN`, `gD`, `coefficient_ge_half`, `additive_correction`, `tendsto_sD`, … | `CompactBoson/Theta.lean` |
| 積理論で下界が定数だけずれる | `BoundaryFlow.product_theory_bound`, `product_theory_gap` | `Core/Discussion.lean`, `CompactBoson/Theta.lean` |
| 式 (6) | `BoundaryFlow.eq6`(仮定 `open_closed`) | `Core/VacuumAmplitude.lean` |
| 式 (7)、`a₀(u) > 0`, `z_B(β) > 0` | `BoundaryFlow.eq7`, `a0_pos`, `zB_pos` | `Core/VacuumAmplitude.lean` |
| 式 (8)、「境界エネルギーの定数シフトは `s_B` に効かない」 | `BoundaryFlow.sB_eq`, `sB_eq_of_zB_shift` | `Core/MainBound.lean`, `Core/Complements.lean` |
| 式 (9), (10) | `BoundaryFlow.eq9`, `eq10` | `Core/MainBound.lean` |
| 「`u → ∞` の極限は真空に射影する」 | `BoundaryFlow.tendsto_a0_atTop` | `Core/Discussion.lean` |
| 式 (11) ⟹ 圧力の下界 | `qei_lower_bound`, `BoundaryFlow.pressure_ge` | `Analysis/DirichletTestFunctions.lean`, `Core/VacuumAmplitude.lean` |
| 式 (12) | `BoundaryFlow.meanD_eq_pressure`, `meanD_le` | `Core/VacuumAmplitude.lean` |
| 式 (15), (16)(S4 節の形、`u = 2/3`) | `reflection_positivity_bound`, `jensen_spectral`, `BoundaryFlow.rp_jensen`, `eq16` | `Hilbert/Positivity.lean`, `Core/VacuumAmplitude.lean` |
| 式 (15), (16)(一般の `u`)、「任意の固定した `u` で … 無限のエントロピー損失は排除される」 | `BoundaryFlow.rp_jensen_general`, `eq16_general`, `sB_ge_of_aspect_ratio`, `exists_residual_entropy_of_aspect_ratio` | `Core/Complements.lean`, `Core/Discussion.lean` |
| 式 (17) | `BoundaryFlow.eq17` | `Core/VacuumAmplitude.lean` |
| 交差+凸性 ⟹ 接線評価、`2c/9` はツイスト場の次元 | `mutualInfo_tangent_bound`, `convexOn_log_tsum_exp`, `twistFieldDim_three` | `Analysis/LogConvex.lean`, `Core/Discussion.lean` |
| 式 (18) | `BoundaryFlow.eq18_integral`, `eq18` | `Core/LowTemperature.lean` |
| 式 (19) | `BoundaryFlow.eq19`, `eq19_log`, `a0_inv_sq_le` | `Core/LowTemperature.lean` |
| `C_B(T) → 0`(`T ↓ 0`) | `BoundaryFlow.tendsto_CB`, `contDiffOn_log_zB` | `Core/LowTemperature.lean` |
| 式 (20) | `Orbifold.sUV_eq` | `Orbifold/Main.lean` |
| 式 (21) | `Orbifold.eq21`, `I3_ge_of_main_bound`, `I3_le_of_S6`, `I2_le_of_S6`, `I3fun_ge_of_flow` | `Orbifold/Main.lean`, `Orbifold/Link.lean` |
| 式 (22) 上界 | `Orbifold.entropy_loss_le_of_flow`, `entropy_loss_le` | `Orbifold/Link.lean`, `Orbifold/Main.lean` |
| 式 (22) 下界:(S8) ⟹ `z_orb = z_h^N/√N!` ⟹ `s_B = N s_h − ½ log N!` | `Orbifold.zB_orbifold`, `sB_orbifold`, `s0_of_singlet_projection`, `sUV_of_singlet_projection` | `Orbifold/Link.lean` |
| 式 (22) | `Orbifold.eq22_of_singlet_projection`, `eq22` | `Orbifold/Link.lean`, `Orbifold/Main.lean` |
| 式 (22) 後の最適性の注意 | `Orbifold.coefficient_one_optimal`, `no_bound_from_I2`, `coefficient_lt_one_impossible` | `Orbifold/Main.lean`, `Orbifold/Link.lean` |
| Discussion:折り畳んだ導線 `s_imp(T) ≥ −2[I⁽³⁾(1/2) + c]` | `BoundaryFlow.folded_wire_bound` | `Core/Discussion.lean` |
| Discussion:中心電荷が有界な族で `s_B(0) → −∞` なら `I⁽³⁾(x) → ∞` | `tendsto_I3fun_atTop_of_tendsto_s0_atBot` | `Core/Discussion.lean` |

### 補足資料

| 論文 | Lean の定理 | ファイル |
|---|---|---|
| S1:`det Q = 1`、`ϑ(1/t) = tϑ(t)`(Poisson 再和)、式 (S1)、`I⁽³⁾ = log R + O(1)` | `Q_det`, `theta_inv`, `I3`, `I3_one`, `tendsto_I3_sub_log` | `CompactBoson/Theta.lean` |
| S2:式 (8) ⟺ 式 (1) | `strip_entropy_limit` | `Thermo/Abstract.lean` |
| S2:Dirichlet 固有関数の滑らかな近似 | `exists_testFunction` | `Analysis/DirichletTestFunctions.lean` |
| S3:縫い合わせのスカラー、HS ノルムの下半連続性 | `sewing_scalar`, `sewing_hilbertSchmidt_le`, `hilbertSchmidt_le_of_tendsto`, `trilinear_le_hilbertSchmidt` | `Hilbert/HilbertSchmidt.lean` |
| S3:鏡映 `t ↦ t̄` は `t = 1` を含むキャップを保ち、他の 2 つを入れ替える | `cap_conj_zero`, `cap_conj_one`, `cap_conj_two` | `Geometry/Caps.lean` |
| S3:式 (S2) の代数的内容 | `adjoint_action_L0`, `expectation_eq_zero_of_weight`, `mobius_expectation` | `Hilbert/MobiusCovariance.lean` |
| S4:`tan(π/8) = √2−1`、キャップの包含、`s_* = sin(π/12)` | `tan_pi_div_eight`, `cap_contains_disk`, `sStar_eq_sin` | `Geometry/Caps.lean` |
| S4:反転距離の Möbius 不変性、3 円板の標準形、式 (S3) | `inversiveDist_mobius`, `three_disks_normal_form`, `diskAut_image_disk`, `exists_diskAut_params` | `Geometry/Mobius.lean` |
| S4:`C = 11 + 6√3`、`a`, `d`、`7.20 < cosh ℓ < 7.22`、`ℓ < 8/3`、`λ < 10/9` | `Cinv_eq_sin`, `inversive_inner`, `inversive_outer`, `coshEll_gt`, `coshEll_lt`, `ellStar_lt`, `lamStar_lt` | `Geometry/Constants.lean` |
| **式 (S4)** `35π/288 + 5λℓ/24 < 1295/1296 < 1` | `coefficient_lt`, `coefficient_lt_one` | `Geometry/Constants.lean` |
| S4 の総括 | `geometry_summary` | `Geometry/Assembly.lean` |
| S5:中心差分の不等式 | `centered_difference_bound` | `Analysis/CenteredDifference.lean` |
| S5:熱容量の消失 | `heat_capacity_vanishes` | `Thermo/HeatCapacity.lean` |
| S5:3 次キュムラントの評価 | `abs_iteratedDeriv_three_log_laplaceSum_le` | `Analysis/DiscreteLaplace.lean` |
| S6:指標公式 `#Hom(π₁(Σ_g),S_N)/(N!)^g = (N!)^{g-1} ∑_R (dim R)^{2-2g}` | `Mednykh.symmetric_group_formula`, `Mednykh.frobenius_mednykh_irreducible`, `Mednykh.mednykh_formula` | `Combinatorics/Mednykh.lean` |
| S6:トーラス・種数 2 の数え上げ、`p(N) ≤ 2^N` | `card_commuting_pairs`, `card_genus_two_lower`, `card_genus_two_upper`, `card_conjClasses_perm`, `card_partition_le_two_pow` | `Combinatorics/SurfaceGroupCount.lean` |
| S6:式 (S8)(一重項への射影) | `singlet_bounds`, `permTrace_eq_prod_cycles`, `orbifoldSum_eq_sym` | `Orbifold/Singlet.lean` |
| S6:レプリカ面の種数、スピン構造の因子 | `replica_genus`, `single_interval_genus`, `spin_structure_factor`, `cover_genus_sum_le` | `Orbifold/Link.lean`, `Orbifold/Main.lean` |

### 形式化していない記述

次の記述は、Lean の定理として導出していません(主結果の導出には使われません)。

* 「各有限 `N` でツイスト場の OPE により `x → 0` で `I⁽³⁾(x) → 0`」(本文 4 ページ)。
  `TwistData` は恒等項の規格化を含まないため、この極限は導けません(`c = 1` モデルの
  `freeBosonTwistVac` はこの性質をもつ例です)。
* 「区間の端点での紫外発散は `I⁽ⁿ⁾(x)` で相殺する」(1 ページ)。スカラーの補題
  `renyiMutualInfo_rescale` があるだけです。
* 「Neumann 境界の境界ポテンシャルの第 1 高調波は次元 `1/R²` をもち、`R > 1` で relevant に
  なって Dirichlet 境界への流れを起こす」(2 ページ)。算術 `first_harmonic_relevant`
  (`R > 1 → 1/R² < 1`)だけで、`g_N` から `g_D` への流れは形式化していません。
  「第 1 のボソンは次元 `1/(2R²)` のスカラーをもつ」も、不等式 `product_theory_gap` だけです。
* 「右辺は同一の共形境界条件に対する基底状態の Casimir 圧力である」(3 ページ)。
  `neg_deriv_casimir_energy` は引用した公式を微分しているだけで、導出ではありません。
* 「軽いバルク励起はそれ自体で式 (12) を満たしうる」、「Rényi 指数 2 では切断の両側が円環になり、
  縫い合わせに使える円が 2 つしかない」(3 ページ)。
* 「`C_B(T)` が `T → 0` で高さ一定の狭いピークを増やしても式 (4) の積分は有限でありうる」
  (4 ページ)。
* S3 節の「3 つの単連結なキャップ」の単連結性(連結成分であることまでは証明しています)。
* 導入部の Ising の例そのもの(端点の値 `0` と `−½ log 2` は、Orbifold の定理の仮定 `hUV`,
  `hIR` としてのみ現れます)、図 1 そのもの(傾きの極限値は証明済み)、実験・文献への言及。

S3 節の Koebe 反復の収束と円形一様化、S4 節の Dirichlet エネルギーの単調性の議論、
S6 節の熱核評価 (S7) は、証明の対象ではなく、上の信頼境界の表の入力に含まれています。

## 形式化上の注意

* **`s_B` の定義**:Lean では式 (8) `s_B(T) = −F_B'(T)` を定義とし、論文の定義である式 (1) は
  定理 `BoundaryFlow.eq1` として証明しています(極限の一意性により両者は同じ量です)。
* **`log z_B` の `C²` 性**:論文は `C_B = T ∂_T s_B` を使いますが、形式化では 2 階微分可能性を
  仮定せず、S5 節の議論から導出しています(`contDiffOn_log_zB`)。
* **式 (16) の一般の `u`**:仮定 `P_vac` が S4 節の分解 `e^{-πD/3} U e^{-ℓD}` を固定しているため、
  一般の `u` の式 (16) は S4 節の形(`2/3 → u`、`1 → u + 1/3`)で述べています。
* **式 (22) の下界**:`Orbifold.eq22_of_flows`、`s0_of_uniform_field` は
  `s_B = N s_h − ½ log N!` を仮定として受け取る補助的な形です。論文どおり (S8) から導出した形は
  `eq22_of_singlet_projection` です。Lean の式 (22) は任意の流れの集合 `flows` について述べて
  おり、`s_UV` は定数 `−½ log N!` です。一様磁場の流れが実際に `s_UV` から始まること
  (`T → ∞` で `s_B → s_UV`)は `sUV_of_singlet_projection` で、1 コピーの紫外端の値 `hUV` を
  仮定します。
* **S6 節の指標公式**:任意の有限群に対する Frobenius–Mednykh 公式として証明しています
  (Mathlib の Wedderburn–Artin の定理と Maschke の定理から、既約表現全体にわたる和として導出)。
  論文が実際に使う帰結(トーラスの重み `p(N)`、種数 2 の重みが `N!` と `N!·p(N)` の間)は、
  それとは独立に初等的な数え上げでも証明しています。
* **「`u → ∞` で式 (10) の Casimir 項が発散する」**には `c > 0` が必要です
  (`BoundaryFlow.tendsto_eq10_rhs_atBot`)。`c = 0` では右辺は恒等的に `0` です。
* **Lean の慣習**:`Real.sqrt` は負の数で `0`、除算は 0 除算で `0`、`Real.log` は
  `Real.log 0 = 0`・負の数では `log |x|` という値を返すため、必要な箇所には正値性の仮定
  (`0 < R`、`0 < u` など)が付いています。
* 各モジュール冒頭の docstring に、対応する論文の箇所と、論文の記述との細かな差異
  (向きの規約、極での扱いなど)を記載しています。

## ファイル構成

```
ImpurityBound/
  Core/        仮定の構造体(Setup)、論文の主要定理、補完(Complements, Discussion)
  Hilbert/     対角作用素 e^{-sD}、鏡映正値性と Jensen、HS ノルム、Möbius 共変性
  Analysis/    離散 Laplace 和、中心差分、Dirichlet 試験関数、対数凸性
  Thermo/      熱力学的な抽象定理(式 (9), (4), (18))、熱容量の消失
  Geometry/    S4 節の幾何と数値評価
  CompactBoson/  S1 節
  Combinatorics/ S6 節の数え上げと指標公式
  Orbifold/    式 (S8)、式 (20)–(22)
  Model/       仮定の無矛盾性を示すモデル(c = 0、c = 1)、不純物の追加
scripts/AxiomAudit.lean   公理監査(全宣言の公理、インポート漏れ)
scripts/kernel-replay.sh  カーネル再検証(leanchecker、1 モジュールずつ)
docs/BLUEPRINT.md         形式化の設計書(英語、作業時の仕様書。最終状態は本 README が正)
```
