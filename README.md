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

## 何が検証されているか(重要)

これは物理の論文です。場の量子論からの入力(開閉双対性、熱的 g 定理、量子エネルギー不等式、
レプリカ面の縫い合わせ評価など)は Mathlib から導出できないため、**Lean の `axiom` としてではなく、
構造体のフィールド(=定理の仮定)として明示**しています(`ImpurityBound/Core/Setup.lean`)。

* **証明されていること**:それらの仮定から論文の結論に至るすべての演繹、および論文中の純粋数学
  (S1 節のテータ関数、S4 節の幾何と数値評価、S2・S5 節の解析、S6 節の組合せ論など)。
  `sorry`・独自公理・`native_decide` は一切なく、全宣言が Lean 標準の 3 公理
  (`propext`, `Classical.choice`, `Quot.sound`)だけに依存します。
* **仮定されていること**:下の「信頼境界」の表にある物理的入力。これらの正しさ自体
  (たとえば S3 節の Koebe 反復による一様化、S4 節の Dirichlet エネルギーの単調性、
  S7 の熱核評価)は形式化の対象外です。
* **仮定の無矛盾性**:`ImpurityBound/Model/Trivial.lean` で、仮定の構造体を実際に満たす例
  (`c = 0` の自明なバルク理論と、切り離された有限準位の不純物)を構成しています。
  `c > 0` の具体例(実際の CFT)は Lean 内に構成していないので、`c > 0` での充足可能性は
  モデルによっては示されていません。

## 検証の実行方法

```bash
lake exe cache get                      # Mathlib のビルドキャッシュを取得
lake build                              # ライブラリ全体をビルド
lake env lean scripts/AxiomAudit.lean   # 全宣言の公理監査 + インポート漏れの検査
lake env leanchecker $(find ImpurityBound -name '*.lean' | sort | sed 's#/#.#g; s#\.lean$##')
                                        # 全モジュールのカーネル再検証
```

* `scripts/AxiomAudit.lean` は `ImpurityBound.*` モジュールで定義された**すべての宣言**の依存関係を
  たどり、標準 3 公理以外(`sorryAx` や `native_decide` 由来の公理を含む)が 1 つでもあれば
  失敗します。また、`ImpurityBound/` 以下にルートモジュールからインポートされていない `.lean`
  ファイル(=ビルドも監査もされないファイル)があれば失敗します。
* 公理監査はカーネルによる型検査の代わりではありません。型検査は `lake build` が行い、
  `leanchecker` が各モジュールの宣言を独立にカーネルで再検証します。

GitHub Actions(`.github/workflows/lean.yml`)でも同じビルド・監査・再検証を実行します。

環境:Lean `v4.36.0`、Mathlib `v4.36.0`。

## 信頼境界:物理的入力(`Core/Setup.lean`)

| 入力(論文) | Lean での形 |
|---|---|
| コンパクト・ユニタリ CFT、真空の一意性、バルクギャップ `Δ₁ > 0` | `BulkCFT.basis`, `Δ`, `vac`, `Δ_vac`, `gap_pos`, `gap_le`, `c_nonneg` |
| 式 (14)+S3・S4 節:3 穴球面の振幅のノルムが `exp I⁽³⁾(1/2)` 以下 | `BulkCFT.P`, `P_bound` |
| 真空で埋めた円環の転送作用素 `P(Ω,v) = e^{-πD/3} U e^{-ℓD} v`(S4 節) | `BulkCFT.U`, `U_vac`, `P_vac`(`ℓ = Geometry.ellStar`) |
| 反線形な鏡映 `Θ` | `BulkCFT.Θ`, `Θ_vac` |
| 閉チャネル状態 `e^{-πuD}|B_β⟩` と半群則 | `BoundaryFlow.ψt`, `ψt_semigroup` |
| 開チャネルの離散スペクトルと有限な Gibbs トレース | `BoundaryFlow.κ`, `E`, `κ_nonempty`, `summable_gibbs` |
| 式 (6):開閉双対性 | `BoundaryFlow.open_closed` |
| 熱的 g 定理(`F_B` は凹)、`z_B` の微分可能性 [4,5] | `BoundaryFlow.g_theorem`, `zB_differentiable` |
| 式 (11):カイラル量子エネルギー不等式、`p = ⟨T_ξξ⟩ + ⟨T_ηη⟩` | `BoundaryFlow.qei` |
| 鏡映正値性:`(v,w) ↦ ⟨ψ_u|P(Θv,w)⟩` が半正定値 | `BoundaryFlow.rp` |
| 式 (S2):Möbius 共変性 `⟨D⟩_{U†ψ_u} = λ⟨D⟩_{ψ_u}`(`λ = Geometry.lamStar`) | `BoundaryFlow.mobius` |
| `e^{2I⁽³⁾(x)}` の正係数展開、ツイスト場 4 点関数の交差対称性 | `TwistData.expansion`, `crossing` |
| 対称オービフォールド:式 (20)、(S6)、(S7)、Ising 1 コピーの損失 | `Orbifold/Main.lean` の各定理の仮定 |
| コンパクトボソンのレプリカ公式 (S1)、`g_N`, `g_D`(式 (5)) | `CompactBoson/Theta.lean` の定義 `I3`, `gN`, `gD` |

幾何定数 `ℓ`, `λ` は仮定ではなく**定義**であり、それが S4 節の幾何量そのものであること
(3 円板の Möbius 標準形、反転距離、式 (S3))は `Geometry/Assembly.lean` の
`geometry_summary` で証明されています。

## 論文との対応

### 本文

| 論文 | Lean の定理 | ファイル |
|---|---|---|
| 式 (1) `s_B = ½ lim[S_BB − (πc/3)LT]` | `BoundaryFlow.eq1` | `Core/LowTemperature.lean` |
| 式 (2), (13)、交差比 1/2 の配置 | `renyiEntropy`, `trace_ratio_eq_exp_two_mutualInfo`, `crossRatio …` | `Analysis/LogConvex.lean` |
| **式 (3) 第 1 行** | `BoundaryFlow.main_bound` | `Core/MainBound.lean` |
| **式 (3) 第 2 行** | `TwistData.main_bound_cross_ratio`, `TwistData.tangent_bound` | `Core/MainBound.lean` |
| **式 (3) 全体** | `main_theorem` | `Core/MainBound.lean` |
| 共形境界 `g_B ≥ exp[−I⁽³⁾(1/2) − c]` | `BoundaryFlow.conformal_boundary_bound` | `Core/MainBound.lean` |
| 残留エントロピーの存在と有限性 | `BoundaryFlow.tendsto_sB`, `s0_ge` | `Core/LowTemperature.lean` |
| 式 (4) | `BoundaryFlow.eq4` | `Core/LowTemperature.lean` |
| 「クロスオーバーの無限列」の注意 | `BoundaryFlow.crossover_losses` | `Core/LowTemperature.lean` |
| 式 (5)、コンパクトボソンの議論(係数 ≥ 1/2、補正 ≥ (log 2)/36 など) | `gN`, `gD`, `coefficient_ge_half`, `additive_correction`, `tendsto_sD`, … | `CompactBoson/Theta.lean` |
| 式 (6) | `BoundaryFlow.eq6`(仮定 `open_closed`) | `Core/VacuumAmplitude.lean` |
| 式 (7)、`a₀(u) > 0`, `z_B(β) > 0` | `BoundaryFlow.eq7`, `a0_pos`, `zB_pos` | `Core/VacuumAmplitude.lean` |
| 式 (8) | `BoundaryFlow.sB_eq` | `Core/MainBound.lean` |
| 式 (9), (10) | `BoundaryFlow.eq9`, `eq10` | `Core/MainBound.lean` |
| 式 (11) ⟹ 圧力の下界 | `qei_lower_bound`, `BoundaryFlow.pressure_ge` | `Analysis/DirichletTestFunctions.lean`, `Core/VacuumAmplitude.lean` |
| 式 (12) | `BoundaryFlow.meanD_eq_pressure`, `meanD_le` | `Core/VacuumAmplitude.lean` |
| 式 (15), (16) | `reflection_positivity_bound`, `jensen_spectral`, `BoundaryFlow.rp_jensen`, `eq16` | `Hilbert/Positivity.lean`, `Core/VacuumAmplitude.lean` |
| 式 (17) | `BoundaryFlow.eq17` | `Core/VacuumAmplitude.lean` |
| 交差+凸性 ⟹ 接線評価 | `mutualInfo_tangent_bound`, `convexOn_log_tsum_exp` | `Analysis/LogConvex.lean` |
| 式 (18) | `BoundaryFlow.eq18_integral`, `eq18` | `Core/LowTemperature.lean` |
| 式 (19) | `BoundaryFlow.eq19`, `eq19_log`, `a0_inv_sq_le` | `Core/LowTemperature.lean` |
| `C_B(T) → 0`(`T ↓ 0`) | `BoundaryFlow.tendsto_CB`, `contDiffOn_log_zB` | `Core/LowTemperature.lean` |
| 式 (20) | `Orbifold.sUV_eq` | `Orbifold/Main.lean` |
| 式 (21) | `Orbifold.eq21`, `I3_ge_of_main_bound`, `I3_le_of_S6`, `I2_le_of_S6` | `Orbifold/Main.lean` |
| 式 (22) | `Orbifold.eq22`, `entropy_loss_le`, `entropy_loss_uniform_field` | `Orbifold/Main.lean` |
| 式 (22) 後の最適性の注意 | `Orbifold.coefficient_one_optimal`, `no_bound_from_I2`, `coefficient_lt_one_impossible` | `Orbifold/Main.lean`, `Orbifold/Link.lean` |
| 式 (21), (22) を `main_theorem` から導出(`c = N/2` の `BoundaryFlow` に対して) | `Orbifold.I3fun_ge_of_flow`, `entropy_loss_le_of_flow`, `eq22_of_flows` | `Orbifold/Link.lean` |

### 補足資料

| 論文 | Lean の定理 | ファイル |
|---|---|---|
| S1:`det Q = 1`、`ϑ(1/t) = tϑ(t)`(Poisson 再和)、式 (S1)、`I⁽³⁾ = log R + O(1)` | `Q_det`, `theta_inv`, `I3`, `I3_one`, `tendsto_I3_sub_log` | `CompactBoson/Theta.lean` |
| S2:式 (8) ⟺ 式 (1) | `strip_entropy_limit` | `Thermo/Abstract.lean` |
| S2:Dirichlet 固有関数の滑らかな近似 | `exists_testFunction` | `Analysis/DirichletTestFunctions.lean` |
| S3:縫い合わせのスカラー、HS ノルムの下半連続性 | `sewing_scalar`, `sewing_hilbertSchmidt_le`, `hilbertSchmidt_le_of_tendsto`, `trilinear_le_hilbertSchmidt` | `Hilbert/HilbertSchmidt.lean` |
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

## 形式化上の注意

* **`s_B` の定義**:Lean では式 (8) `s_B(T) = −F_B'(T)` を定義とし、論文の定義である式 (1) は
  定理 `BoundaryFlow.eq1` として証明しています(極限の一意性により両者は同じ量です)。
* **`log z_B` の `C²` 性**:論文は `C_B = T ∂_T s_B` を使いますが、形式化では 2 階微分可能性を
  仮定せず、S5 節の議論から導出しています(`contDiffOn_log_zB`)。
* **S6 節の指標公式**:論文が引用している指標公式
  `#Hom(π₁(Σ_g), S_N)/(N!)^g = (N!)^{g-1} ∑_R (dim R)^{2-2g}` は、任意の有限群に対する
  Frobenius–Mednykh 公式として証明しています(`Combinatorics/Mednykh.lean`。Mathlib の
  Wedderburn–Artin の定理と Maschke の定理から、既約表現全体にわたる和として導出)。
  論文が実際に使う帰結(トーラスの重み `p(N)`、種数 2 の重みが `N!` と `N!·p(N)` の間)は、
  それとは独立に初等的な数え上げでも証明しています(`Combinatorics/SurfaceGroupCount.lean`)。
* **Lean の慣習**:`Real.log`、`Real.sqrt`、除算は定義域の外でジャンク値 `0` を返すため、
  必要な箇所には正値性の仮定(`0 < R` など)が付いています。
* 各モジュール冒頭の docstring に、対応する論文の箇所と、論文の記述との細かな差異
  (向きの規約、極での扱いなど)を記載しています。

## ファイル構成

```
ImpurityBound/
  Core/        仮定の構造体(Setup)と論文の主要定理
  Hilbert/     対角作用素 e^{-sD}、鏡映正値性と Jensen、HS ノルム、Möbius 共変性
  Analysis/    離散 Laplace 和、中心差分、Dirichlet 試験関数、対数凸性
  Thermo/      熱力学的な抽象定理(式 (9), (4), (18))、熱容量の消失
  Geometry/    S4 節の幾何と数値評価
  CompactBoson/  S1 節
  Combinatorics/ S6 節の数え上げ
  Orbifold/    式 (S8)、式 (20)–(22)
  Model/       仮定の無矛盾性を示すモデル
scripts/AxiomAudit.lean   公理監査
docs/BLUEPRINT.md         形式化の設計書(英語)
```
