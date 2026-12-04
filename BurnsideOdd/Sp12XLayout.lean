import BurnsideOdd.Sp12XStretch

namespace BurnsideOdd.Sp12X

open RankCtx RankR Ind S71 S71d GapMid Sp12C RunCls

variable {α : Type*}

theorem seg_concat (A B : List α) {i j : ℕ} (le : i ≤ j) :
    seg (A++B) i j = seg A i j ++ seg B (i-A.length) (j-A.length) := by
  by_cases left : j ≤ A.length
  · rw [show j-A.length=0 by omega,show i-A.length=0 by omega]
    simp [seg,List.take_append_of_le_length left]
  · simp only [seg,List.take_append,List.take_of_length_le (by omega : A.length ≤ j),List.drop_append]

def leftWing (C D L : List α) (q s pp qq : ℕ) :=
  seg C (min q s) s ++ D ++ seg L pp qq

def midSlice (L M : List α) (pp qq : ℕ) := seg M (pp-L.length) (qq-L.length)

def rightWing (C E L M R : List α) (t e pp qq : ℕ) :=
  seg R (pp-(L.length+M.length)) (qq-(L.length+M.length)) ++ E ++ seg C e (max t e)

theorem window_eq {C X L M R D E W : List α} {q t s e pp qq : ℕ}
    (window : seg C q t = W) (qt : q ≤ t) (tc : t ≤ C.length) (se : s ≤ e)
    (ec : e ≤ C.length) (pq : pp ≤ qq) (spell : seg C s e = D ++ seg X pp qq ++ E)
    (old : X=L++M++R) :
    W = seg (leftWing C D L q s pp qq ++ midSlice L M pp qq ++ rightWing C E L M R t e pp qq)
      (q-min q s) (t-min q s) := by
  let lo := min q s
  let hi := max t e
  have ext : seg C lo hi = seg C lo s ++ seg C s e ++ seg C e hi := by
    rw [seg_append C (show lo ≤ s by exact Nat.min_le_right ..) se ec,
      seg_append C (by dsimp [lo]; omega) (by dsimp [hi]; omega) (by dsimp [hi]; omega)]
  have lh : lo ≤ hi := by dsimp [lo,hi]; omega
  have hc : hi ≤ C.length := by dsimp [hi]; omega
  have room : q-lo+(t-q) ≤ (seg C lo hi).length := by
    rw [GapMid.length_seg C lh hc]; dsimp [lo,hi]; omega
  have emb := GapMid.seg_shift (GapMid.split3 C lh hc) (r:=q-lo) (l:=t-q) room
  have len : (C.take lo).length=lo := by simp only [List.length_take]; dsimp [lo]; omega
  rw [len,show lo+(q-lo)=q by dsimp [lo]; omega,show q+(t-q)=t by omega,
    show q-lo+(t-q)=t-lo by dsimp [lo]; omega,window,ext,spell,old,
    seg_concat (L++M) R pq,seg_concat L M pq] at emb
  simpa only [leftWing,midSlice,rightWing,lo,hi,List.length_append,List.append_assoc] using emb

theorem pre_window {m n k : ℕ} (T : TowerFull m n 12 0 (k : ℕ∞))
    {A B A' E B' V a₀ a₁ G L R : Wd m} {kr mm}
    (h : Pre T (tieCR T) (T.dec k) A B A' E B' V a₀ a₁ G kr mm 12 L R) :
    let C := Cw T (T.dec k) A' E B'
    let q := q0 T (T.dec k) A' E B' L
    seg C q (q+12*V.length)=GapMid.pw V 12 ∧ q+12*V.length ≤ C.length := by
  let C := Cw T (T.dec k) A' E B'
  have eq := P719.decomp C A' B'
  have mid : P719.dM C A' B' = L ++ GapMid.pw V 12 ++ R := h.2.2.2.1
  rw [mid] at eq
  have word : C = (P719.lcp C A' ++ L) ++ GapMid.pw V 12 ++ (R ++ P719.dQ C A' B') := by
    conv_lhs => rw [eq]
    simp only [List.append_assoc]
  have segw := GapMid.seg_eq word
  have size := congrArg List.length word
  change seg C ((P719.lcp C A').length+L.length) _ = _ ∧ _ ≤ C.length
  simp only [List.length_append,length_pw] at segw size
  exact ⟨segw, by change (P719.lcp C A').length+L.length+12*V.length ≤ C.length; omega⟩

end BurnsideOdd.Sp12X
