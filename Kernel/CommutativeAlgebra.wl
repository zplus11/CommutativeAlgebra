(* ::Package:: *)

(* ::Section:: *)
(*Package Header*)


BeginPackage["Taggar`CommutativeAlgebra`"];


HilbertPolynomial;
HilbertSeries;
Ideal;
IdealElementQ;
IdealGenerators;
IdealIntersection;
IdealQuotient;
IdealSaturation;
IdealVariables;
KrullDimension;
SubidealQ;


RadicalMembership;


Begin["`Private`"];


(* ::Section:: *)
(*Definitions*)


(* ::Subsection:: *)
(*Internal helpers*)


normalise[gens_List, vars_List, meta_Association] :=
	Module[
		{mod, dom, clean, gb},

		mod = Lookup[meta, Modulus, 0];
		dom = Lookup[meta, CoefficientDomain, Automatic];
		clean = DeleteCases[Expand[gens], 0];

		If[clean === {},
			Return[Ideal[{}, vars, meta]]];

		gb = GroebnerBasis[clean, vars,
			MonomialOrder -> DegreeReverseLexicographic,
			Modulus -> mod,
			CoefficientDomain -> dom];

		If[AnyTrue[gb, # =!= 0 && Variables[#] === {} &],
			gb = {1}];

		Ideal[gb, vars, meta]]


minimal[{}] := {}
minimal[exps_List] :=
	Module[
		{sorted = DeleteDuplicates[exps], keep = {}},
		
		(* sort by total degree and then lexo *)
		Do[
			If[NoneTrue[keep, AllTrue[e - #, NonNegative] &],
				AppendTo[keep, e]],
			{e, sorted}];
		
		keep]


hilnum[{}, n_Integer, t_] := 1
hilnum[exps_List, n_Integer, t_] /; MemberQ[exps, ConstantArray[0, n]] := 0
hilnum[exps_List, n_Integer, t_] :=
	Module[
		{counts, pivot, sub, quot},
		
		counts = Total[Unitize[exps]];
		pivot = First @ Ordering[counts, -1];
		sub = Delete[#, pivot]& /@ Select[exps, #[[pivot]] == 0 &];
		quot = minimal[MapAt[Max[# - 1, 0] &, #, pivot]& /@ exps];
		
		Expand[(1 - t) hilnum[sub, n - 1, t] +
			t hilnum[quot, n, t]]]


hildat[Ideal[gens_List, vars_List, meta_Association]] :=
	Module[
		{t, n, lm, exps, num, m = 0},
		
		If[gens === {1},
			Return[{0, 0, t}]];
		
		n = Length[vars];
		If[gens === {},
			Return[{1, n, t}]];
		
		lm = First[MonomialList[#, vars, "DegreeReverseLexicographic"]] & /@
			gens;
		exps = minimal[Exponent[#, vars] & /@ lm];
		num = hilnum[exps, n, t];
		While[num =!= 0 \[And] (num /. t -> 1) === 0,
			num = Expand @ PolynomialQuotient[num, 1 - t, t];
			m++];
		
		{num, n - m, t}]


intersect[
	Ideal[g1_List, vars1_List, meta1_Association],
	Ideal[g2_List, vars2_List, meta2_Association]
] :=
	Module[
		{t, gb},
		
		(* both must be compatible *)
		If[vars1 =!= vars2 || meta1 =!= meta2,
			Return[$Failed]];

		Which[
			g1 === {} \[Or] g2 === {},
				Ideal[{}, vars1, meta1],
			g1 === {1},
				Ideal[g2, vars1, meta1],
			g2 === {1},
				Ideal[g1, vars1, meta1],
			True,
				t = Unique["tag$"];
				
				gb = GroebnerBasis[
					Join[t*g1, (1 - t)*g2],
					Prepend[vars1, t],
					{t},
					MonomialOrder -> EliminationOrder,
					Evaluate[opt[meta1]]];
				
				normalise[gb, vars1, meta1]]]


quotient[Ideal[gens_List, vars_List, meta_Association], f_] :=
	Module[
		{inter, qgens},
		
		If[Expand[f] === 0,
			Return[Ideal[{1}, vars, meta]]];
		If[gens === {1},
			Return[Ideal[{1}, vars, meta]]];
		If[gens === {},
			Return[Ideal[{}, vars, meta]]];
		
		inter = intersect[
			Ideal[gens, vars, meta],
			normalise[{f}, vars, meta]];
		qgens = First[First[PolynomialReduce[#, {f}, vars,
					Evaluate[opt[meta]]]]] & /@
			IdealGenerators[inter];
		
		normalise[qgens, vars, meta]]


opt[meta_Association] :=
	Sequence[
		Modulus -> Lookup[meta, Modulus, 0],
		CoefficientDomain -> Lookup[meta, CoefficientDomain, Automatic]]


(* ::Subsection:: *)
(*API*)


Ideal // ClearAll;
Options[Ideal] =
	{Modulus -> 0, CoefficientDomain -> Automatic};
Ideal::usage =
	"Ideal[generators, variables] represents the ideal on generators and variables.";


Ideal[gens_List, vars_List, opts : OptionsPattern[]] :=
	normalise[gens, vars,
		<|Modulus -> OptionValue[Modulus],
		  CoefficientDomain -> OptionValue[CoefficientDomain]|>]
Ideal[gens_List, opts : OptionsPattern[]] :=
	Ideal[gens, Variables[gens], opts]


IdealGenerators // ClearAll;
IdealGenerators::usage =
	"IdealGenerators[ideal] returns the associated variables of ideal.";
IdealGenerators[Ideal[gens_List, _List, _Association]] := gens


IdealVariables // ClearAll;
IdealVariables::usage =
	"IdealVariables[ideal] returns the associated variables of ideal.";
IdealVariables[Ideal[_List, vars_List, _Association]] := vars


IdealElementQ // ClearAll;
RadicalMembership // ClearAll;
Options[IdealElementQ] = {RadicalMembership -> False};
IdealElementQ::usage =
	"IdealElementQ[ideal, f] checks whether f belongs to ideal.";
RadicalMembership::usage =
	"RadicalMembership is an option for checking radical membership in ideals.";
IdealElementQ[
	Ideal[gens_List, vars_List, meta_Association],
	f_,
	opts : OptionsPattern[]] :=
		Module[
			{t, gb},
		
			If[gens === {1} \[Or] Expand[f] === 0, Return[True]];
			If[gens === {}, Return[False]];

			(* if radical membership *)
			If[TrueQ[OptionValue[RadicalMembership]],
				t = Unique["rad$"];

				gb = GroebnerBasis[
					Append[gens, 1 - t*f],
					Prepend[vars, t],
					MonomialOrder -> DegreeReverseLexicographic,
					Evaluate[opt[meta]]];
				
				Return[gb === {1}]];
		
			(* otherwise *)
			Last[
				PolynomialReduce[
					f, gens, vars,
					MonomialOrder -> DegreeReverseLexicographic,
					Evaluate[opt[meta]]]] === 0]


SubidealQ // ClearAll;
SubidealQ::usage =
	"SubidealQ[ideal, sub] checks if sub is a subideal of ideal.";
SubidealQ[ideal_Ideal, subideal_Ideal] :=
	AllTrue[IdealGenerators[subideal],
		IdealElementQ[ideal, #] &]


IdealIntersection // ClearAll;
IdealIntersection::usage =
	"IdealIntersection[ideals] gives the intersection of ideals.";


IdealIntersection[ideal_Ideal] :=
	ideal
IdealIntersection[ideal1_Ideal, ideal2_Ideal] :=
	intersect[ideal1, ideal2]
IdealIntersection[ideal1_Ideal, ideal2_Ideal, ideals__Ideal] :=
	Fold[IdealIntersection,
		IdealIntersection[ideal1, ideal2], {ideals}]


IdealQuotient // ClearAll;
IdealQuotient::usage =
	"IdealQuotient[ideal, subideal] quotients the ideal by subideal.";
IdealQuotient[ideal_Ideal, subideal : Ideal[g_List, _List, _Association]] :=
	Which[
		g === {},
			Ideal[{1}, IdealVariables[ideal], ideal[[3]]],
		g === {1},
			ideal,
		True,
			IdealIntersection @@ (quotient[ideal, #] & /@ g)]
IdealQuotient[i1_Ideal, f_] := quotient[i1, f]


IdealSaturation // ClearAll;
IdealSaturation::usage =
	"IdealSaturation[ideal, f] returns the saturation of ideal by f.";


IdealSaturation[Ideal[gens_List, vars_List, meta_Association], f_] :=
	Module[
		{t, gb},
		
		If[Expand[f] === 0 \[Or] gens === {1},
			Return[Ideal[{1}, vars, meta]]];
		If[gens === {},
			Return[Ideal[{}, vars, meta]]];
			
		t = Unique["sat$"];
		gb = GroebnerBasis[
			Append[gens, 1 - t * f],
			Prepend[vars, t],
			{t},
			MonomialOrder -> EliminationOrder,
			Evaluate[opt[meta]]];
		
		normalise[gb, vars, meta]]
IdealSaturation[ideal_Ideal, Ideal[g_List, _List, _Association]] :=
	Which[
		g === {},
			Ideal[{1}, IdealVariables[ideal], ideal[[3]]],
		g === {1},
			ideal,
		True,
			IdealIntersection @@ (IdealSaturation[ideal, #] & /@ g)]


HilbertSeries // ClearAll;
HilbertSeries::usage =
	"HilbertSeries[ideal, t] calculates the Hilbert series of t in ideal.";
HilbertSeries[ideal_Ideal, t_] :=
	Module[
		{num, k, tVar},
		
		{num, k, tVar} = hildat[ideal];
		Factor[(num /. tVar -> t) / (1 - t)^k]]


KrullDimension // ClearAll;
KrullDimension::usage =
	"KrullDimension[ideal] gives the Krull dimension of ideal.";
KrullDimension[ideal_Ideal] :=
	If[IdealGenerators[ideal] === {1},
		Return[-1],
		Part[hildat[ideal], 2]]


HilbertPolynomial // ClearAll;
HilbertPolynomial::usage =
	"HilbertPolynomial[ideal, d] gives the Hilbert polynomial of ideal in d.";
HilbertPolynomial[ideal_Ideal, d_] :=
	Module[
		{num, k, tVar, coeffs},
		
		{num, k, tVar} = hildat[ideal];
		If[k <= 0,
			Return[0]];
		coeffs = CoefficientList[num, tVar];
		Expand @ Sum[
			coeffs[[j]] * Binomial[d - (j - 1) + k - 1, k - 1],
			{j, Length[coeffs]}]]


(* ::Section::Closed:: *)
(*Package Footer*)


End[];
EndPackage[];
