import BurnsideOdd.Tau10.EqualityRows_positioned_inverse
import BurnsideOdd.Tau10.EqualityRows_facing_edit
import BurnsideOdd.Tau10.SlackRows_shared

namespace BurnsideOdd.TenRows.EqualityRows

open Classical RankR RankCtx Ind S71c S71d GapMid Sp12U WindowBranches

variable {m n k : ℕ} {s : Final5.Stage3 m n 10 (k+1)} {w : WindowBranches.Window s}

theorem ordinary_shared (odd : n%2=1) (floor : 377≤n) {X A W Co L q R P u a v N d T M B hat V : Wd m}
    (fixed : A∈(rankData s.val (tieCR s.val) (s.val.dec (k+1))).Can)
    (scan : X∈S47.SCan (ctxR s.val) ((n:ℚ)-115)) (canW : W∈(ctxR s.val).Can)
    (dc : d∈(ctxR s.val).Root) (ha : a∈(ctxR s.val).Root) (cp : (ctxR s.val).IsCompl a u v)
    (turn : Turned s.val (tieCR s.val) X P u (N++GapMid.pw d 10++T))
    (single : (ctxR s.val).can (P++v++(N++GapMid.pw d 10++T))=M++GapMid.pw d 10++T)
    (des : (ctxR s.val).HatOcc P u (N++GapMid.pw d 10++T) B hat V)
    (sp : M++GapMid.pw d 10++T=B++hat++V) (edge : B.length+hat.length<M.length)
    (xCo : Co <+: X) (aCo : Co <+: A) (inCo : P.length+u.length<Co.length)
    (lp : L <+: X) (we : W=L++q++R) (mx : (ctxR s.val).MaxOcc L q R)
    (space : ((P++u++N)++GapMid.pw d 10).length≤L.length) (inv : SlackRows.SiteInverse s L q R A) :
    ∃ J U V₁ V₂, (ctxR s.val).LongOcc 53 A P u J ∧ (ctxR s.val).HatOcc P u J B hat U ∧
      ∃ V₃, SharedEnd ((TState.ofWord (ctxR s.val) 53 X).sys (ctxR s.val))
        ((TState.ofWord (ctxR s.val) 53 A).sys (ctxR s.val)) V₁ V₂ V₃ P.length := by
  let H := GapMid.pw d 10
  have pw : (P++u++N)++H <+: X := ⟨T,by simpa only [H,List.append_assoc] using turn.1.1.symm⟩
  obtain ⟨G,gl⟩ := List.prefix_of_prefix_length_le pw lp space
  obtain ⟨J,wa,ma⟩ := L510.maxOcc_prefix_transfer xCo aCo turn.1.1 turn.1.2.1 inCo
  obtain ⟨g,back,hg,comp,deep,room,ret⟩ := inv
  have mhat := des
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,maxHat⟩ := mhat
  have old : (P++u++N)++H++(G++q++R)∈(ctxR s.val).Can := by simpa only [we,←gl,List.append_assoc] using canW
  rw [←gl] at mx ret
  obtain ⟨_,_,returned,_,_,_,U,_,word,_,held⟩ := SlackRows.anchor_square (s:=s) floor dc hg single old mx comp deep room
    (ret.trans wa) sp maxHat edge.le
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  obtain ⟨b,hb,fr,big⟩ := turn.1.2.2
  have sz := ax.root_length_eq hb ha fr cp.fracPower (by change 53*b.length≤u.length at big;change 11*b.length≤u.length;omega)
  have len : 11*a.length≤u.length := by change 53*b.length≤u.length at big;omega
  have read := scan.2 a ha u ⟨P,_,turn.1.1.symm⟩ cp.fracPower
  have reserve : u.length+31*a.length≤n*a.length := by
    exact_mod_cast (by nlinarith [Nat.cast_nonneg (α:=ℚ) a.length] : (u.length:ℚ)+31*a.length≤(n:ℚ)*a.length)
  have sc := ordinary_factor_scan odd floor fixed
  have bare : (ctxR s.val).LongOcc 53 A P u J := ⟨wa,ma,turn.1.2.2⟩
  have hA := SlackRows.designated_hat floor ha cp len reserve (wa ▸ sc.1) ma des (returned.symm.trans word) held
  have Hx := GapMid.wordHyp_Z s.val (by decide) (by change (n:ℚ)-115+74≤n;linarith) scan
  have fl : (377:ℚ)≤n := by exact_mod_cast floor
  have HA := GapMid.wordHyp_Z s.val (by decide) (by change (n:ℚ)/2+31+74≤n;linarith) sc
  obtain ⟨rx,ex⟩ := xCo
  obtain ⟨ra,ea⟩ := aCo
  obtain ⟨U₀,J₁,J₂,shared⟩ := SlackRows.shared_guard_hat (ctxR_std s.val (by decide) (by omega)) le_rfl
    (ex.symm ▸ Hx) (ea.symm ▸ HA) (ex.symm ▸ turn.1) (ea.symm ▸ bare) inCo des hA
  exact ⟨J,U,U₀,J₁,bare,hA,J₂,ex ▸ ea ▸ shared⟩

end BurnsideOdd.TenRows.EqualityRows
