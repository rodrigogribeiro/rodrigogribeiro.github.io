{
  description = "The construction of the number systems (N, Z, Q, R, C), formalized in Agda";

  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/nixos-25.05";
  };

  outputs =
    { self, nixpkgs }:
    let
      stdlibVersion = "2.2";
      stdlibHash = "sha256-/Fy5EOSbVNXt6Jq0yKSnlNPW4SYfn+eCTAYFnMZrbR0=";
      entryPoint = "src/Everything.agda";
      systems = [
        "x86_64-linux"
        "aarch64-linux"
        "x86_64-darwin"
        "aarch64-darwin"
      ];
      forAllSystems = f: nixpkgs.lib.genAttrs systems (system: f nixpkgs.legacyPackages.${system});
      stdlibFor =
        pkgs:
        pkgs.agdaPackages.standard-library.overrideAttrs (_: {
          version = stdlibVersion;
          src = pkgs.fetchFromGitHub {
            owner = "agda";
            repo = "agda-stdlib";
            rev = "v${stdlibVersion}";
            hash = stdlibHash;
          };
        });
      agdaFor = pkgs: pkgs.agda.withPackages [ (stdlibFor pkgs) ];
      formalizationFor =
        pkgs:
        pkgs.stdenv.mkDerivation {
          pname = "number-constructions";
          version = "0.1";
          src = ./.;
          nativeBuildInputs = [ (agdaFor pkgs) ];
          buildPhase = ''
            runHook preBuild
            agda ${entryPoint}
            runHook postBuild
          '';
          installPhase = ''
            runHook preInstall
            mkdir -p $out
            cp -r src number-constructions.agda-lib $out/
            { agda --version | head -1
              echo "agda-stdlib ${stdlibVersion}"
            } > $out/VERIFIED
            runHook postInstall
          '';
        };
    in
    {
      packages = forAllSystems (pkgs: {
        default = formalizationFor pkgs;
        agda = agdaFor pkgs;
        stdlib = stdlibFor pkgs;
      });

      checks = forAllSystems (pkgs: {
        typecheck = formalizationFor pkgs;
      });

      devShells = forAllSystems (pkgs: {
        default = pkgs.mkShell {
          packages = [ (agdaFor pkgs) ];
        };
      });
    };
}
