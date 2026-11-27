/* Go Check Yourself Mirror — Theme, Filter, Clipboard & Local SHA-256 Tool */
(function () {
  "use strict";

  var htmlEl = document.documentElement;
  var themeBtn = document.getElementById("theme-toggle");
  var savedTheme = null;
  try {
    savedTheme = window.localStorage.getItem("gcy-mirror-theme");
  } catch (e) {
    savedTheme = null;
  }

  function applyTheme(mode) {
    var m = mode === "night" ? "night" : "paper";
    htmlEl.setAttribute("data-theme", m);
    if (themeBtn) {
      themeBtn.textContent = m === "night" ? "Paper" : "Night";
      themeBtn.setAttribute("aria-pressed", m === "night" ? "true" : "false");
    }
    try {
      window.localStorage.setItem("gcy-mirror-theme", m);
    } catch (e) {
      /* ignore storage restrictions */
    }
  }

  if (savedTheme) {
    applyTheme(savedTheme);
  } else if (window.matchMedia && window.matchMedia("(prefers-color-scheme: dark)").matches) {
    applyTheme("night");
  } else {
    applyTheme("paper");
  }

  if (themeBtn) {
    themeBtn.addEventListener("click", function () {
      var cur = htmlEl.getAttribute("data-theme");
      applyTheme(cur === "night" ? "paper" : "night");
    });
  }

  /* Copy buttons */
  document.addEventListener("click", function (ev) {
    var btn = ev.target.closest(".copy-btn");
    if (!btn) return;
    var text = btn.getAttribute("data-copy") || "";
    var orig = btn.textContent;
    function markCopied() {
      btn.textContent = "Copied";
      window.setTimeout(function () { btn.textContent = orig; }, 1400);
    }
    if (navigator.clipboard && navigator.clipboard.writeText) {
      navigator.clipboard.writeText(text).then(markCopied).catch(function () {});
    } else {
      var ta = document.createElement("textarea");
      ta.value = text;
      ta.setAttribute("readonly", "");
      ta.style.position = "absolute";
      ta.style.left = "-9999px";
      document.body.appendChild(ta);
      ta.select();
      try { document.execCommand("copy"); markCopied(); } catch (e) {}
      document.body.removeChild(ta);
    }
  });

  /* Release search + AMS/MSC category filter */
  var searchInput = document.getElementById("release-search");
  var filterBtns = Array.prototype.slice.call(document.querySelectorAll(".filter-btn"));
  var cards = Array.prototype.slice.call(document.querySelectorAll(".release-card"));
  var crossCards = Array.prototype.slice.call(document.querySelectorAll(".cross-ref-card"));
  var catGroups = Array.prototype.slice.call(document.querySelectorAll(".category-group"));
  var countEl = document.getElementById("release-count");
  var emptyEl = document.getElementById("no-results");
  var activeCategory = "ALL";

  function applyFilters() {
    if (!cards.length) return;
    var q = searchInput ? searchInput.value.trim().toLowerCase() : "";
    var visible = 0;
    cards.forEach(function (card) {
      var cats = (card.getAttribute("data-categories") || card.getAttribute("data-category") || "").split("|");
      var blob = card.getAttribute("data-search") || "";
      var okCat = activeCategory === "ALL" || cats.indexOf(activeCategory) !== -1;
      var okQ = !q || blob.indexOf(q) !== -1;
      var show = okCat && okQ;
      card.hidden = !show;
      if (show) visible += 1;
    });
    crossCards.forEach(function (cc) {
      var cCat = cc.getAttribute("data-category") || "";
      var blob = cc.getAttribute("data-search") || "";
      var okCat = activeCategory === "ALL" || cCat === activeCategory;
      var okQ = !q || blob.indexOf(q) !== -1;
      cc.hidden = !(okCat && okQ);
    });
    catGroups.forEach(function (grp) {
      var gCards = Array.prototype.slice.call(grp.querySelectorAll(".release-card, .cross-ref-card"));
      var anyVisible = gCards.some(function (el) { return !el.hidden; });
      grp.hidden = !anyVisible;
    });
    if (countEl) countEl.textContent = String(visible);
    if (emptyEl) emptyEl.hidden = visible !== 0;
  }

  if (searchInput) {
    searchInput.addEventListener("input", applyFilters);
  }
  filterBtns.forEach(function (btn) {
    btn.addEventListener("click", function () {
      activeCategory = btn.getAttribute("data-category") || "ALL";
      filterBtns.forEach(function (b) { b.classList.remove("is-selected"); });
      btn.classList.add("is-selected");
      applyFilters();
    });
  });

  /* Local Browser SHA-256 Verifier (Web Crypto API, zero upload) */
  var dataScript = document.getElementById("gcy-checksum-data");
  var fileInput = document.getElementById("sha-file-input");
  var dropzone = document.getElementById("sha-dropzone");
  var resultBox = document.getElementById("sha-result");
  var pinnedList = [];
  if (dataScript) {
    try { pinnedList = JSON.parse(dataScript.textContent || "[]"); } catch (e) { pinnedList = []; }
  }

  function hexFromBuffer(buf) {
    var bytes = new Uint8Array(buf);
    var out = "";
    for (var i = 0; i < bytes.length; i += 1) {
      out += bytes[i].toString(16).padStart(2, "0");
    }
    return out;
  }

  function renderHashMessage(title, detail, stateClass) {
    if (!resultBox) return;
    resultBox.className = "sha-result has-output " + stateClass;
    resultBox.textContent = "";
    var strong = document.createElement("strong");
    strong.textContent = title;
    resultBox.appendChild(strong);
    var p = document.createElement("div");
    p.style.marginTop = "0.3rem";
    p.textContent = detail;
    resultBox.appendChild(p);
  }

  function hashFile(file) {
    if (!file || !resultBox) return;
    if (!window.crypto || !window.crypto.subtle) {
      renderHashMessage("Web Crypto unavailable", "Run sha256sum or Get-FileHash locally in your terminal.", "is-nomatch");
      return;
    }
    renderHashMessage("Computing SHA-256 locally...", file.name + " (" + file.size.toLocaleString() + " bytes)", "");
    file.arrayBuffer().then(function (buf) {
      return window.crypto.subtle.digest("SHA-256", buf);
    }).then(function (digest) {
      var hex = hexFromBuffer(digest);
      var match = null;
      for (var i = 0; i < pinnedList.length; i += 1) {
        if (pinnedList[i].sha256 === hex) {
          match = pinnedList[i];
          break;
        }
      }
      if (match) {
        renderHashMessage(
          "EXACT SHA-256 MATCH (" + match.kind + ")",
          match.slug + " / " + match.filename + " (DOI " + match.doi + ") — SHA-256: " + hex,
          "is-match"
        );
      } else {
        renderHashMessage(
          "No matching pinned digest in this mirror",
          file.name + " — Computed SHA-256: " + hex,
          "is-nomatch"
        );
      }
    }).catch(function () {
      renderHashMessage("Could not read file locally", "Verify with sha256sum or Get-FileHash in your terminal.", "is-nomatch");
    });
  }

  if (fileInput) {
    fileInput.addEventListener("change", function () {
      if (fileInput.files && fileInput.files[0]) hashFile(fileInput.files[0]);
    });
  }
  if (dropzone) {
    ["dragenter", "dragover"].forEach(function (evName) {
      dropzone.addEventListener(evName, function (ev) {
        ev.preventDefault();
        dropzone.classList.add("is-dragover");
      });
    });
    ["dragleave", "drop"].forEach(function (evName) {
      dropzone.addEventListener(evName, function (ev) {
        ev.preventDefault();
        dropzone.classList.remove("is-dragover");
      });
    });
    dropzone.addEventListener("drop", function (ev) {
      if (ev.dataTransfer && ev.dataTransfer.files && ev.dataTransfer.files[0]) {
        hashFile(ev.dataTransfer.files[0]);
      }
    });
  }
})();
